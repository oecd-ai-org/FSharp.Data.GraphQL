/// The names of operations and the variables that they define
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.OperationTests

open System
open System.Text
open Xunit

open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

[<Fact>]
let ``Validation of many operations completes quickly`` () =
    // Counting every operation name against all definitions is quadratic in the number of operations
    let document = StringBuilder ()
    for i in 0..23_999 do
        document.AppendLine $"query Q%i{i} {{ a }}" |> ignore
    let actual = runIsolated (fun () -> validate (document.ToString ()))
    actual |> equals Success

[<Fact>]
let ``Operation name uniqueness ignores a fragment with the same name`` () =
    let actual = validate "query A { ...A } fragment A on Query { a }"
    actual |> equals Success

[<Fact>]
let ``Operation name uniqueness reports each duplicated name once in definition order`` () =
    let actual =
        getContext "query B { a } query A { a } query B { b } query A { c } query B { d }"
        |> validateOperationNameUniqueness
    actual
    |> errorMessages
    |> equals [
        "Operation 'B' has 3 definitions. Each operation name must be unique."
        "Operation 'A' has 2 definitions. Each operation name must be unique."
    ]

[<Fact>]
let ``Variable uniqueness compares the names of variables and not their types and default values`` () =
    getContext "query($a: Int, $b: Int, $a: String, $a: Int = 1) { hello }"
    |> validateVariableUniqueness
    |> errorMessages
    |> equals [ "A variable '$a' is declared 3 times in the operation. Variables must be unique in their operations." ]

[<Fact>]
let ``Variable uniqueness of many variables with the same hash code completes quickly`` () =
    // The hash code of a list forgets its first item after thirty-two more of them
    let tail = String.Join (", ", Seq.replicate 32 "1")
    let definitions = String.Join (", ", Seq.init 10_000 (fun i -> $"$v: [Int] = [%i{i}, %s{tail}]"))
    let context = getContext $"query(%s{definitions}) {{ list(x: $v) }}"
    runIsolated (fun () -> validateVariableUniqueness context |> errorMessages)
    |> equals [ "A variable '$v' is declared 10000 times in the operation. Variables must be unique in their operations." ]

[<Fact>]
let ``Unused variable rule completes quickly for many variables and values`` () =
    // Searching the whole document once per variable takes twenty thousand passes over a hundred thousand values
    let variables = String.Join (" ", Seq.init 20_000 (fun i -> $"$v%i{i}: Int"))
    let values = String.Join (", ", Seq.init 100_000 string)
    let context = getContext $"query Q(%s{variables}) {{ a(list: [%s{values}]) }}"
    let errors = runIsolated (fun () -> validateAllVariablesUsed context |> errorMessages)
    errors |> List.length |> equals 20_000
    errors
    |> List.head
    |> equals "A variable '$v0' is not used in operation 'Q'. Every variable must be used."

[<Fact>]
let ``Unused variable rule completes quickly for many fragments when the operation uses most variables itself`` () =
    // A set keeps the slots of the items removed from it: passing two hundred thousand empty slots for each of a hundred thousand
    // fragments takes far longer than the timeout
    let variables = String.Join (" ", Seq.init 200_000 (fun i -> $"$v%i{i}: Int"))
    let values = String.Join (" ", Seq.init 199_999 (fun i -> $"$v%i{i}"))
    let spreads = String.Join (" ", Seq.init 100_000 (fun i -> $"...F%i{i}"))
    let fragments = String.Join (" ", Seq.init 100_000 (fun i -> $"fragment F%i{i} on Query {{ list(x: $v0) }}"))
    let context = getContext $"query Q(%s{variables}) {{ list(x: [%s{values}]) %s{spreads} }} %s{fragments}"
    runIsolated (fun () -> validateAllVariablesUsed context |> errorMessages)
    |> equals [ "A variable '$v199999' is not used in operation 'Q'. Every variable must be used." ]

[<Fact>]
let ``Unused variable rule finds variables in nested values and fragments`` () =
    let actual =
        getContext
            """query Q($inList: Int, $inObject: Int, $inFragment: Int, $unused: Int) {
  a(list: [1, [$inList]], object: { nested: { value: $inObject } })
  ...F
}
fragment F on Query { b(value: $inFragment) ...F }"""
        |> validateAllVariablesUsed
    actual
    |> errorMessages
    |> equals [ "A variable '$unused' is not used in operation 'Q'. Every variable must be used." ]

[<Fact>]
let ``Unused variable rule does not follow the fragments of an operation without variables`` () =
    // There is nothing to report, so collecting the variables the fragment uses for each of the operations takes
    // millions of steps for no reason
    let usages = String.Join (", ", Seq.init 10_000 (fun i -> $"$v%i{i}"))
    let document = StringBuilder ()
    for i in 0..2_999 do
        document.AppendLine $"query Q%i{i} {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (actual, allocated) = runIsolated (fun () -> allocatedBy (fun () -> validateAllVariablesUsed context))
    actual |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Unused variable rule asks a fragment only about the variables not found yet`` () =
    // Each operation defines one variable, which only the fragment can use, and the fragment uses thousands of variables
    let usages = String.Join (", ", Seq.init 10_000 (fun i -> $"$v%i{i}"))
    let document = StringBuilder ()
    for i in 0..2_999 do
        document.AppendLine $"query Q%i{i}($v0: Int) {{ ...B }}" |> ignore
    document.AppendLine "query Unused($unused: Int) { ...B }" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (actual, allocated) = runIsolated (fun () -> allocatedBy (fun () -> validateAllVariablesUsed context))
    actual
    |> errorMessages
    |> equals [ "A variable '$unused' is not used in operation 'Unused'. Every variable must be used." ]
    Assert.InRange (allocated, 0L, allocationBudget)
