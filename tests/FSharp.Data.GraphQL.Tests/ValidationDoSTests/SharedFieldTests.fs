/// The fields of a fragment, which every spread of it selects again
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.SharedFieldTests

open System
open System.Text
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Types
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

[<Fact>]
let ``Validation reports the path of every selection of a failing field`` () =
    getContext "{ ...F outer: field { ...F } } fragment F on Query { a(x: 1, x: 2) }"
    |> validateArgumentUniqueness
    |> errorsOf
    |> List.map errorPath
    |> equals [ [ "F"; "a" ]; [ "a" ]; [ "outer"; "a" ] ]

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
let ``Fragment type condition rule lists the object types of an interface once`` () =
    // Listing the thousand object types that a selection on the interface can be of, again for each of the fragments in
    // it, takes gigabytes
    let field : FieldDef<obj> = Define.Field ("value", IntType, (fun _ _ -> 0))
    let fragments = String.Join (" ", Seq.replicate 10_000 "... on T0 { id }")
    let context = getItemsContext (Seq.replicate 1_000 field) $"fragment F on Item {{ %s{fragments} }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateFragmentSpreadIsPossible context))
    result |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Fragment type condition rule compares the object types of two interfaces once`` () =
    // The interfaces have twenty thousand object types each and share the last one only, so comparing them goes through all of
    // them: doing it again for each of the fragments takes hundreds of millions of lookups
    let interfaceType (name : string) =
        let objectType (objectName : string) =
            Introspection.IntrospectionTypeRef.Named (Introspection.IntrospectionType.Object (objectName, ValueNone, [||], [||]))
        let possibleTypes = [|
            for i in 1..20_000 do
                objectType $"%s{name}%i{i}"
            objectType "Both"
        |]
        Introspection.IntrospectionType.Interface (name, ValueNone, [||], possibleTypes)
    let schemaInfo = {
        SchemaTypes = Map [ for name in [| "First"; "Second" |] -> name, interfaceType name ]
        QueryType = ValueNone
        SubscriptionType = ValueNone
        MutationType = ValueNone
        Directives = [||]
    }
    let fragments = String.Join (" ", Seq.replicate 20_000 "... on Second { __typename }")
    let context = getValidationContext schemaInfo (Parser.parse $"fragment F on First {{ %s{fragments} }}")
    let actual = runOnSmallStack quickTimeout (fun () -> validateFragmentSpreadIsPossible context)
    actual |> equals Success

[<Fact>]
let ``Fragment spread rules look the fragments up by name`` () =
    // Searching all fragment definitions for every spread is quadratic in the number of fragments
    let document = StringBuilder ()
    document.Append "{" |> ignore
    for i in 0..39_999 do
        document.Append $" ...F%i{i}" |> ignore
    document.AppendLine " }" |> ignore
    for i in 0..39_999 do
        document.AppendLine $"fragment F%i{i} on Query {{ a }}"
        |> ignore
    let context = getContext (document.ToString ())
    let struct (spreadTargets, labels) =
        runIsolated (fun () -> struct (validateFragmentSpreadTargetDefined context, validateDeferStreamDirectiveLabels context))
    spreadTargets |> equals Success
    labels |> equals Success
