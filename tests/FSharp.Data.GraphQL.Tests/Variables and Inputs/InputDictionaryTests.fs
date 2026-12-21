// The MIT License (MIT)

module FSharp.Data.GraphQL.Tests.InputDictionaryTests

open System
open System.Collections
open System.Collections.Generic
open System.Collections.Immutable
open System.Dynamic
open System.Text.Json
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Parser
open FSharp.Data.GraphQL.Types
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.ValidationResult

#nowarn "40"

let RangeType =
    Define.InputObject<ExpandoObject>(
        "Range",
        [ Define.Input ("min", IntType); Define.Input ("max", Nullable IntType) ],
        fun range ->
            let range = range :> IDictionary<string, obj>
            match range.TryGetValue "max" with
            | true, (:? (int option) as max) when max.IsSome && max.Value < (range["min"] :?> int) ->
                ValidationError [
                    {
                        new IGQLError with
                            member _.Message = "Range 'max' must not be lower than 'min'"
                    }
                ]
            | _ -> Success
    )

let rec FilterType =
    DefineRec.InputObject<ExpandoObject>(
        "Filter",
        fun () -> [
            Define.Input ("name", Nullable StringType)
            Define.Input ("range", Nullable RangeType)
            Define.Input ("ranges", Nullable (ListOf RangeType))
            Define.Input ("not", Nullable FilterType)
            Define.Input ("limit", Nullable IntType, Some 10)
        ]
    )

let PairType =
    Define.InputObject<Dictionary<string, obj>>("Pair", [ Define.Input ("key", StringType); Define.Input ("value", Nullable StringType) ])

let ObjectPairType =
    Define.InputObject<obj>("ObjectPair", [ Define.Input ("key", StringType); Define.Input ("value", Nullable StringType) ])

let ReadOnlyPairType =
    Define.InputObject<IReadOnlyDictionary<string, obj>>(
        "ReadOnlyPair",
        [ Define.Input ("key", StringType); Define.Input ("value", Nullable StringType) ]
    )

/// A dictionary with a constructor that matches the GraphQL fields, so coercion creates it through that constructor.
type ConstructedPair (key : string) =
    inherit Dictionary<string, obj> ()
    member _.Key = key

let ConstructedPairType =
    Define.InputObject<ConstructedPair>("ConstructedPair", [ Define.Input ("key", StringType) ])

/// Renders a coerced input value with the .NET shape it has: dictionaries with sorted keys, and options as Some.
let rec render (value : obj) =
    match value with
    | null -> "null"
    | :? string as s -> $"\"%s{s}\""
    | :? IDictionary<string, obj> as dictionary ->
        dictionary
        |> Seq.sortBy _.Key
        |> Seq.map (fun pair -> $"%s{pair.Key}: %s{render pair.Value}")
        |> String.concat ", "
        |> fun fields -> $"{{%s{fields}}}"
    | _ when
        value.GetType().IsGenericType
        && Type.op_Equality (value.GetType().GetGenericTypeDefinition(), typedefof<_ option>)
        ->
        let inner = value.GetType().GetProperty("Value").GetValue value
        $"Some(%s{render inner})"
    | :? IEnumerable as items ->
        items
        |> Seq.cast<obj>
        |> Seq.map render
        |> String.concat ", "
        |> fun items -> $"[%s{items}]"
    | _ -> string value

let private execute (query : string) (variables : string) =
    let captured = ref (null : obj)
    let capture (ctx : ResolveFieldContext) (_ : obj) =
        captured.Value <-
            match ctx.TryArg<obj> "input" with
            | ValueSome input -> input
            | ValueNone -> null
        "ok"
    let schema =
        Schema (
            Define.Object (
                "Query",
                [
                    Define.Field ("filter", StringType, [ Define.Input ("input", Nullable FilterType) ], capture)
                    Define.Field ("pair", StringType, [ Define.Input ("input", PairType) ], capture)
                    Define.Field ("objectPair", StringType, [ Define.Input ("input", ObjectPairType) ], capture)
                    Define.Field ("readOnlyPair", StringType, [ Define.Input ("input", ReadOnlyPairType) ], capture)
                    Define.Field ("constructedPair", StringType, [ Define.Input ("input", ConstructedPairType) ], capture)
                ]
            )
        )
    let variables =
        JsonDocument.Parse(variables).RootElement.Deserialize<ImmutableDictionary<string, JsonElement>>(serializerOptions)
    let result =
        sync
        <| Executor(schema).AsyncExecute(parse query, getMockInputContext, variables = variables)
    struct (result, captured.Value)

let private expectInput (expected : string) struct (result, captured : obj) =
    ensureDirect result <| fun _ errors -> empty errors
    Assert.Equal (expected, render captured)

let private nested =
    """{name: "a", range: {min: 1, max: 2}, ranges: [{min: 3}, {min: 4, max: null}], not: {name: "b", limit: 5}}"""

let private nestedJson =
    """{"name": "a", "range": {"min": 1, "max": 2}, "ranges": [{"min": 3}, {"min": 4, "max": null}], "not": {"name": "b", "limit": 5}}"""

let private nestedExpected =
    """{limit: Some(10), name: Some("a"), not: Some({limit: Some(5), name: Some("b")}), range: Some({max: Some(2), min: 1}), ranges: Some([{min: 3}, {max: null, min: 4}])}"""

[<Fact>]
let ``Execute fills nested dictionary input objects from an inline literal`` () =
    execute $"{{ filter(input: %s{nested}) }}" "{}"
    |> expectInput nestedExpected

[<Fact>]
let ``Execute fills nested dictionary input objects from a variable`` () =
    execute "query ($input: Filter) { filter(input: $input) }" $"""{{"input": %s{nestedJson}}}"""
    |> expectInput nestedExpected

[<Fact>]
let ``Execute fills a dictionary input object field from a variable inside an inline literal`` () =
    execute "query ($range: Range) { filter(input: {range: $range}) }" """{"range": {"min": 1}}"""
    |> expectInput "{limit: Some(10), range: Some({min: 1})}"

[<Fact>]
let ``Execute keeps an explicit null field and omits a missing field`` () =
    execute "query ($input: Filter) { filter(input: $input) }" """{"input": {"name": null}}"""
    |> expectInput "{limit: Some(10), name: null}"

[<Fact>]
let ``Execute fills a Dictionary input object`` () =
    execute """{ pair(input: {key: "k", value: "v"}) }""" "{}"
    |> expectInput """{key: "k", value: Some("v")}"""

[<Fact>]
let ``Execute fills a dictionary input object passed whole as a variable`` () =
    execute "query ($input: Pair!) { pair(input: $input) }" """{"input": {"key": "k"}}"""
    |> expectInput """{key: "k"}"""

[<Fact>]
let ``Execute runs the validator of a dictionary input object`` () =
    let struct (result, _) = execute "{ filter(input: {range: {min: 2, max: 1}}) }" "{}"
    ensureRequestError result
    <| fun errors ->
        errors
        |> hasError "Range 'max' must not be lower than 'min'"

[<Fact>]
let ``Execute reports a missing non-nullable field of a dictionary input object variable`` () =
    let struct (result, _) =
        execute "query ($input: Filter) { filter(input: $input) }" """{"input": {"range": {"max": 1}}}"""
    ensureRequestError result
    <| fun errors -> errors |> hasError "'min'"

[<Fact>]
let ``Execute fills an obj input object as an ImmutableDictionary`` () =
    let struct (_, captured) as result =
        execute "query ($value: String) { objectPair(input: {key: \"k\", value: $value}) }" """{"value": "v"}"""
    result |> expectInput """{key: "k", value: Some("v")}"""
    Assert.IsType<ImmutableDictionary<string, obj>> captured
    |> ignore

[<Fact>]
let ``Execute fills an IReadOnlyDictionary input object passed whole as a variable as an ImmutableDictionary`` () =
    let struct (_, captured) as result =
        execute "query ($input: ReadOnlyPair!) { readOnlyPair(input: $input) }" """{"input": {"key": "k"}}"""
    result |> expectInput """{key: "k"}"""
    Assert.IsType<ImmutableDictionary<string, obj>> captured
    |> ignore

[<Fact>]
let ``Execute creates a dictionary input object through a constructor that matches its fields`` () =
    let struct (result, captured) = execute """{ constructedPair(input: {key: "k"}) }""" "{}"
    ensureDirect result <| fun _ errors -> empty errors
    let pair = Assert.IsType<ConstructedPair> captured
    Assert.Equal ("k", pair.Key)
    Assert.Empty pair
