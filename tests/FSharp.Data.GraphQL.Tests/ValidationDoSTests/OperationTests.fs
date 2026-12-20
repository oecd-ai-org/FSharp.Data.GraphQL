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
    let count = 24_000
    let operation (index : int) = $"query Q%i{index} {{ a }}"
    // The last operation has the longest name, so the builder never grows
    let document = StringBuilder (count * ((operation (count - 1)).Length + Environment.NewLine.Length))
    for i in 0 .. count - 1 do
        document.AppendLine (operation i) |> ignore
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
    |> equals [|
        "Operation 'B' has 3 definitions. Each operation name must be unique."
        "Operation 'A' has 2 definitions. Each operation name must be unique."
    |]

[<Fact>]
let ``Variable uniqueness compares the names of variables and not their types and default values`` () =
    getContext "query($a: Int, $b: Int, $a: String, $a: Int = 1) { hello }"
    |> validateVariableUniqueness
    |> errorMessages
    |> equals [| "A variable '$a' is declared 3 times in the operation. Variables must be unique in their operations." |]

[<Fact>]
let ``Variable uniqueness of many variables with the same hash code completes quickly`` () =
    // The hash code of a list forgets its first item after thirty-two more of them
    let tail = String.Join (", ", Seq.replicate 32 "1")
    let definitions = String.Join (", ", Seq.init 10_000 (fun i -> $"$v: [Int] = [%i{i}, %s{tail}]"))
    let context = getContext $"query(%s{definitions}) {{ list(x: $v) }}"
    runIsolated (fun () -> validateVariableUniqueness context |> errorMessages)
    |> equals [| "A variable '$v' is declared 10000 times in the operation. Variables must be unique in their operations." |]

[<Fact>]
let ``Unused variable rule completes quickly for many variables and values`` () =
    // Searching the whole document once per variable takes twenty thousand passes over a hundred thousand values
    let variables = String.Join (" ", Seq.init 20_000 (fun i -> $"$v%i{i}: Int"))
    let values = String.Join (", ", Seq.init 100_000 string)
    let context = getContext $"query Q(%s{variables}) {{ a(list: [%s{values}]) }}"
    let errors = runIsolated (fun () -> validateAllVariablesUsed context |> errorMessages)
    errors |> Array.length |> equals 20_000
    errors
    |> Array.head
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
    |> equals [| "A variable '$v199999' is not used in operation 'Q'. Every variable must be used." |]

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
    |> equals [| "A variable '$unused' is not used in operation 'Q'. Every variable must be used." |]

[<Fact>]
let ``Unused variable rule counts the variables of the directives of the operation`` () =
    // Another rule reports that the schema does not define the directive: this one tells which variables are used
    let actual =
        getContext
            """query Q($direct: Boolean, $nested: Int, $unused: Int) @dir(if: $direct, values: [{ item: [$nested] }]) { a }"""
        |> validateAllVariablesUsed
    actual
    |> errorMessages
    |> equals [| "A variable '$unused' is not used in operation 'Q'. Every variable must be used." |]


[<Fact>]
let ``Defined variable rule reports the variables that the directives of the operation use without defining them`` () =
    // Another rule reports that the schema does not define the directive: this one tells which variables are defined
    let actual =
        getContext """query Q($direct: Boolean) @dir(if: $direct, value: $undefined) { a }"""
        |> validateVariablesUsesDefined
    actual
    |> errorMessages
    |> equals [|
        "A variable '$undefined' is referenced in an argument 'value' of directive 'dir' on operation 'Q', but that variable is not defined in the operation."
    |]

[<Fact>]
let ``Defined variable rule reports the variables that the directives of an anonymous operation use without defining them`` () =
    let actual =
        getContext """query @dir(value: $undefined) { a }"""
        |> validateVariablesUsesDefined
    actual
    |> errorMessages
    |> equals [|
        "A variable '$undefined' is referenced in an argument 'value' of directive 'dir' on the operation, but that variable is not defined in the operation."
    |]

[<Fact>]
let ``Defined variable rule reports the variables of the directives of the operation before those of its selection set`` () =
    let actual =
        getContext """query Q @dir(value: $first) { a(arg: $second) }"""
        |> validateVariablesUsesDefined
    actual
    |> errorMessages
    |> equals [|
        "A variable '$first' is referenced in an argument 'value' of directive 'dir' on operation 'Q', but that variable is not defined in the operation."
        "A variable '$second' is referenced in argument 'arg' of field with alias or name 'a', but that variable is not defined in the operation."
    |]

[<Fact>]
let ``Defined variable rule and unused variable rule agree on a variable that only a directive of the operation uses`` () =
    let context = getContext """query Q($value: Int) @dir(value: $value) { a }"""
    context |> validateVariablesUsesDefined |> equals Success
    context |> validateAllVariablesUsed |> equals Success
