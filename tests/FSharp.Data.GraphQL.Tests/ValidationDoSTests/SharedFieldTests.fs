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
        errors
        |> List.map (fun error ->
            let path =
                match error.Path with
                | Include path -> List.map string path
                | Skip -> []
            struct (error.Message, path)
        )
        |> Array.ofList
    | Success ->
        fail "Expected validation errors, but the document is valid."
        [||]

[<Fact>]
let ``Validation reports a failing field for every selection of it`` () =
    // One selection in the definition of the fragment, which is validated first, and one for each spread
    validate "{ ...F ...F ...F } fragment F on Query { zz }"
    |> errorsWithPaths
    |> equals [|
        struct ("Field 'zz' is not defined in schema type 'Query'.", [ "F"; "zz" ])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [ "zz" ])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [ "zz" ])
        struct ("Field 'zz' is not defined in schema type 'Query'.", [ "zz" ])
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
    |> equals [ "Field 'id' is not defined in schema type 'Query'." ]

[<Fact>]
let ``Field merging compares the same pair of fields once however many spreads lead to it`` () =
    // Each level selects one field twice and spreads the next fragment twice in it, so the paths to the leaf double
    // with every level while the document stays under the selection limit
    let document = StringBuilder "{ ...F0 ...F0 }"
    for i in 0 .. 9 do
        document.Append $" fragment F%i{i} on Query {{ field {{ ...F%i{i + 1} ...F%i{i + 1} }} }}"
        |> ignore
    document.Append " fragment F10 on Query { a }" |> ignore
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
            [ "F"; "x"; "z" ]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [ "F"; "w" ]
        )
        struct (
            "Field name or alias 'z' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [ "A"; "x"; "z" ]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [ "A"; "w" ]
        )
        struct (
            "Field name or alias 'z' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [ "B"; "x"; "z" ]
        )
        struct (
            "Field name or alias 'w' is referring to fields 'a' and 'b', but they are different fields in the scope of the parent type.",
            [ "B"; "w" ]
        )
    |]
