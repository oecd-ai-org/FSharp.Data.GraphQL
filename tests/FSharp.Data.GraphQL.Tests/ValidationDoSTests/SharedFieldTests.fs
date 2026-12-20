/// The fields of a fragment, which every spread of it selects again
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.SharedFieldTests

open System.Text
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

[<Fact>]
let ``Validation reports a failing field for every selection of it`` () =
    // One selection for each spread, and one in the definition of the fragment
    validate "{ ...F ...F ...F } fragment F on Query { zz }"
    |> errorMessages
    |> equals (List.replicate 4 "Field 'zz' is not defined in schema type 'Query'.")

[<Fact>]
let ``Validation checks a field that a document built in code reuses on another type`` () =
    let document =
        match (Parser.parse "{ me { id } }").Definitions with
        | [ OperationDefinition ({ SelectionSet = [ Field me ] } as operation) ] ->
            // The selection of `id` is one object, selected on the type of `me` and again on the query type
            { Definitions = [ OperationDefinition { operation with SelectionSet = [ Field me; yield! me.SelectionSet ] } ] }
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
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)
