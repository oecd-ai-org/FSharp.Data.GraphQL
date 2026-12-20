/// The literals and the variables of arguments, and the default values of variables
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.InputValueTests

open System
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

[<Fact>]
let ``Validation of a list argument selected by many fragment spreads checks its items once`` () =
    // Checking the five million items of the inlined document built an error for each of them, gigabytes in all
    let items = String.Join (", ", Seq.replicate 5_000 "1")
    let spreads = String.Join (" ", Seq.replicate 1_000 "...F")
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ list(x: [%s{items}]) }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

let private canNotCoerce name =
    $"Argument field or value named '%s{name}' can not be coerced. It does not match a valid literal representation for the type."

[<Fact>]
let ``Validation checks the field of a fragment against the variables of each operation spreading it`` () =
    validate """query A($v: Int) { ...F } query B($v: Int = "text") { ...F } fragment F on Query { list(x: [$v]) }"""
    |> errorMessages
    |> equals [| canNotCoerce "x" |]

[<Fact>]
let ``Validation of a list argument selected by many operations checks its literals once`` () =
    // Checking the items again in each of the operations builds the fields of the input type for each of a million items
    let items = String.Join (", ", Seq.replicate 1_000 """{ name: "x" }""")
    let operations = String.Join (" ", Seq.init 1_000 (fun i -> $"query Q%i{i} {{ ...F }}"))
    let document = Parser.parse $"%s{operations} fragment F on Query {{ items(x: [%s{items}]) }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

let private nonConstantDefault (variable : string) =
    $"A variable '$%s{variable}' has a default value that refers to a variable. A default value must be a constant."

[<Fact>]
let ``Validation of a variable default that refers to its own variable terminates`` () =
    runIsolated (fun () -> validate "query($a: Int = $a) { list(x: [$a]) }" |> errorMessages)
    |> equals [| nonConstantDefault "a" |]

[<Fact>]
let ``Validation of variable defaults that refer to each other terminates`` () =
    runIsolated (fun () -> validate "query($a: Int = $b, $b: Int = $a) { list(x: [$a, $b]) }" |> errorMessages)
    |> equals [| nonConstantDefault "a"; nonConstantDefault "b" |]

[<Theory>]
// Only a directive uses the variable, which no field argument takes, so nothing but its definition can reveal the default
[<InlineData("query($a: Boolean = $a) { hello @include(if: $a) }", "A variable '$a' has a default value that refers to a variable. A default value must be a constant.")>]
[<InlineData("query Q($a: Int, $b: [Int!] = [1, $a]) { list(x: $b) other: list(x: [$a]) }", "A variable '$b' in operation 'Q' has a default value that refers to a variable. A default value must be a constant.")>]
[<InlineData("query($a: String, $i: Item = { name: $a }) { items(x: [$i]) other: items(x: [{ name: $a }]) }", "A variable '$i' has a default value that refers to a variable. A default value must be a constant.")>]
let ``Validation rejects the default of a variable that refers to a variable however it is used`` (document : string) (message : string) =
    validate document |> errorMessages |> equals [| message |]

[<Fact>]
let ``Validation reports the errors of a variable default that has more of them than the limit`` () =
    // Telling the default from a valid one used up the limit of the document, so the errors of the default were left out
    let items = String.Join (", ", Seq.replicate (DocumentLimitsDefaults.MaxValidationErrors + 50) "\"x\"")
    let errors = validate $"query($v: [Int!] = [%s{items}]) {{ list(x: $v) }}" |> errorMessages
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors |> Array.head |> equals (canNotCoerce "x")
    errors
    |> Array.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."

[<Fact>]
let ``Validation reports the errors of the literals of a field that has more of them than the limit`` () =
    // Telling the field from a valid one used up the limit of the document, so the errors of the field were left out
    let items = String.Join (", ", Seq.replicate (DocumentLimitsDefaults.MaxValidationErrors + 50) "\"x\"")
    let errors = validate $"{{ list(x: [%s{items}]) }}" |> errorMessages
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors |> Array.head |> equals (canNotCoerce "x")
    errors
    |> Array.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."

[<Fact>]
let ``Invalid defaults of variables are told from the valid ones by their first error`` () =
    // Collecting all the errors of the 2 000 defaults to throw them away would build 200 000 of them
    let items = String.Join (", ", Seq.replicate (DocumentLimitsDefaults.MaxValidationErrors + 1) "\"x\"")
    let definitions = String.Join (", ", Seq.init 2_000 (fun i -> $"$v%i{i}: [Int!] = [%s{items}]"))
    let fields = String.Join (" ", Seq.init 2_000 (fun i -> $"f%i{i}: list(x: $v%i{i})"))
    let document = Parser.parse $"query(%s{definitions}) {{ %s{fields} }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result
    |> errorMessages
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Invalid default of a variable is checked once however many fields take the variable`` () =
    // The default holds twenty thousand valid objects before the invalid one, and each of the hundred fields reports it
    let objects = String.Join (", ", Seq.replicate 20_000 """{ name: "x" }""")
    let fields = String.Join (" ", Seq.init 100 (fun i -> $"f%i{i}: items(x: $v)"))
    let document = Parser.parse $"query($v: [Item!] = [%s{objects}, {{ name: 1 }}]) {{ %s{fields} }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result |> errorMessages |> Array.distinct |> equals [| canNotCoerce "name" |]
    // Each field reports the error under its own path
    match result with
    | ValidationError errors -> errors |> Seq.map _.Path |> Seq.distinct |> Seq.length |> equals 100
    | Success -> fail "Expected validation errors, but the document is valid."
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Invalid default of a variable is reported under the name of each argument that takes the variable`` () =
    // The second field takes the variable under another name, and the third one under the name of the first
    getContext """query($v: Int = "x") { a: list(x: [$v]) b: items(x: [{ name: $v }]) c: list(x: [$v]) }"""
    |> validateInputValues
    |> equals (
        ValidationError [
            AstError.Create (canNotCoerce "x", [ box "a" ])
            AstError.Create (canNotCoerce "name", [ box "b" ])
            AstError.Create (canNotCoerce "x", [ box "c" ])
        ]
    )

[<Fact>]
let ``Invalid defaults of variables are not searched for a field that references none`` () =
    let definitions = String.Join (", ", Seq.init 10_000 (fun i -> $"$v%i{i}: Int = \"x\""))
    let fields = String.Join (" ", Seq.init 10_000 (fun i -> $"f%i{i}: a"))
    runIsolated (fun () ->
        getContext $"query(%s{definitions}) {{ ...F }} fragment F on Query {{ %s{fields} }}"
        |> validateInputValues
    )
    |> equals Success

[<Fact>]
let ``Invalid variable defaults do not check the literals of a shared field again`` () =
    let items = String.Join (", ", Seq.replicate 1_000 """{ name: "x" }""")
    let operations =
        String.Join (" ", Seq.init 1_000 (fun i -> $"query Q%i{i}($v: Item = {{ name: 1 }}) {{ ...F }}"))
    let context = getContext $"%s{operations} fragment F on Query {{ items(x: [%s{items}, $v]) }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateInputValues context))
    result |> errorMessages |> Array.length |> equals 1_000
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Invalid defaults of variables are searched once for a field that many spreads select`` () =
    // The smaller of the two sets is searched, and both are large: the variables with an invalid default and those used
    let definitions = String.Join (", ", Seq.init 20_000 (fun i -> $"$w%i{i}: Int = \"x\""))
    let values = String.Join (", ", Seq.init 20_000 (fun i -> $"$v%i{i}"))
    let spreads = String.Join (" ", Seq.replicate 24_000 "...F")
    let context = getContext $"query(%s{definitions}) {{ %s{spreads} }} fragment F on Query {{ list(x: [%s{values}]) }}"
    runIsolated (fun () -> validateInputValues context)
    |> equals Success
