/// The fields of a fragment, which every spread of it selects again
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.SharedFieldTests

open System
open System.Text
open System.Text.Json.Serialization
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

/// The messages of the errors along with the paths that they report
let private errorsWithPaths (result : ValidationResult<GQLProblemDetails>) =
    match result with
    | ValidationError errors ->
        [|
            for error in errors ->
                let path =
                    match error.Path with
                    | Include path -> [| for step in path -> string step |]
                    | Skip -> [||]
                struct (error.Message, path)
        |]
    | Success ->
        fail "Expected validation errors, but the document is valid."
        [||]

[<Fact>]
let ``Validation reports a failing field for every selection of it`` () =
    // One selection in the definition of the fragment, which is validated first, and one for each spread
    validate "{ ...F ...F ...F } fragment F on Query { zz }"
    |> errorsWithPaths
    |> equals [|
        struct ("Field 'zz' is not defined in schema type 'Query'.", [| "F"; "zz" |])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [| "zz" |])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [| "zz" |])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [| "zz" |])
    |]

[<Fact>]
let ``Validation reports a failing field of a fragment under the path of every selection of it`` () =
    // The fragment is spread at two different paths, and by two operations
    validate "query A { me { ...F } friend: me { ...F } } query B { me { ...F } } fragment F on User { zz }"
    |> errorsWithPaths
    |> equals [|
        struct ("Field 'zz' is not defined in schema type 'User'.", [| "F"; "zz" |])
        struct ("Field 'zz' is not defined in schema type 'User'.", [| "A"; "me"; "zz" |])
        struct ("Field 'zz' is not defined in schema type 'User'.", [| "A"; "friend"; "zz" |])
        struct ("Field 'zz' is not defined in schema type 'User'.", [| "B"; "me"; "zz" |])
    |]

[<Fact>]
let ``Validation checks a field that a document built in code reuses on another type`` () =
    // The fragment makes validation remember the fields that pass a check, which it does not do without fragments
    let document =
        match (Parser.parse "{ me { id } ...F } fragment F on Query { hello }").Definitions with
        | [ OperationDefinition ({ SelectionSet = [ Field me; spread ] } as operation); fragment ] ->
            // The selection of `id` is one object, selected on the type of `me` and again on the query type
            let selections = [ Field me; yield! me.SelectionSet; spread ]
            { Definitions = [ OperationDefinition { operation with SelectionSet = selections }; fragment ] }
        | _ -> failwith "Unexpected document"
    validateDocument introspectionSchema document
    |> errorMessages
    |> equals [| "Field 'id' is not defined in schema type 'Query'." |]

[<Fact>]
let ``Validation checks a failing field once however many spreads select it`` () =
    // Only the last argument is unknown, so each check of the field goes through all the others
    let arguments = String.Join (", ", Seq.replicate 50_000 "x: []")
    let spreads = String.Join (" ", Seq.replicate 100 "...F")
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ list(%s{arguments}, unknown: 1) }}"
    let struct (errors, allocated) =
        runIsolated (fun () ->
            allocatedBy (fun () ->
                validateDocument introspectionSchema document
                |> errorsWithPaths
            )
        )
    // The definition of the fragment is validated first, then each of the spreads gets the same error under its own path
    let unknownArgument = "Field 'list' of type 'Query' does not have an input named 'unknown' in its definition."
    errors
    |> equals [|
        struct (unknownArgument, [| "F"; "list" |])
        yield! Array.replicate (DocumentLimitsDefaults.MaxValidationErrors - 1) (struct (unknownArgument, [| "list" |]))
        struct ("Too many validation errors, error limit reached. Validation aborted.", [||])
    |]
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Field merging compares the same pair of fields once however many spreads lead to it`` () =
    // Each level selects one field twice and spreads the next fragment twice in it, so the paths to the leaf double
    // with every level while the document stays under the selection limit
    let depth = 10
    // A fragment takes about 60 characters
    let document = StringBuilder ("{ ...F0 ...F0 }", (depth + 1) * 60)
    for i in 0 .. depth - 1 do
        document.Append $" fragment F%i{i} on Query {{ field {{ ...F%i{i + 1} ...F%i{i + 1} }} }}"
        |> ignore
    document.Append $" fragment F%i{depth} on Query {{ a }}" |> ignore
    let document = Parser.parse (document.ToString ())
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Field merging reports a conflicting pair of fields for every selection set that brings it`` () =
    // Two operations spread the fragment, which is validated for itself as well, so each of the three has the same two
    // conflicting pairs: one at the top of the fragment, and one inside the merged selections of the two `x` fields
    validate "query A { ...F } query B { ...F } fragment F on Query { x: field { z: a } x: field { z: b } w: a w: b }"
    |> errorsWithPaths
    |> equals [|
        struct (
            "Field name or alias 'z' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "F"; "x"; "z" |]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "F"; "w" |]
        )
        struct (
            "Field name or alias 'z' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "A"; "x"; "z" |]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "A"; "w" |]
        )
        struct (
            "Field name or alias 'z' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "B"; "x"; "z" |]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [| "B"; "w" |]
        )
    |]
