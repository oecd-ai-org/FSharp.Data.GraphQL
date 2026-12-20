/// <summary>
/// How the selections of an object are collected into the fields that it is executed with, which is what
/// <see href="https://spec.graphql.org/September2025/#CollectFields()">CollectFields</see> of the specification defines.
/// </summary>
module FSharp.Data.GraphQL.Tests.CollectFieldsTests

#nowarn "40"

open System
open System.Collections.Generic
open System.Collections.Immutable
open System.Text.Json
open System.Text.Json.Serialization
open System.Threading
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Types

/// How many times the resolvers that count their calls were called
let mutable private calls = 0

let private countCall () = Interlocked.Increment &calls

let private petType =
    Define.Interface<string>("Pet", [ Define.Field ("name", StringType); Define.Field ("home", StringType) ])

let private loudType =
    Define.Interface<string>("Loud", [ Define.Field ("name", StringType); Define.Field ("volume", IntType) ])

let private dogType =
    Define.Object<string>(
        name = "Dog",
        fields = [
            Define.Field ("name", StringType, (fun _ _ -> "Rex"))
            Define.Field ("home", StringType, (fun _ _ -> "Kennel"))
            Define.Field ("volume", IntType, (fun _ _ -> 11))
        ],
        interfaces = [ petType; loudType ],
        isTypeOf = (fun value -> value = box "Dog")
    )

let private catType =
    Define.Object<string>(
        name = "Cat",
        fields = [
            Define.Field ("name", StringType, (fun _ _ -> "Tom"))
            Define.Field ("home", StringType, (fun _ _ -> "Sofa"))
        ],
        interfaces = [ petType ],
        isTypeOf = (fun value -> value = box "Cat")
    )

/// Every number is an object whose fields show which object they come from
let rec private nodeType : ObjectDef<int> =
    DefineRec.Object<int>(
        name = "Node",
        fieldsFn =
            fun () -> [
                Define.Field ("x", IntType, (fun _ number -> number * 10 + 1))
                Define.Field ("y", IntType, (fun _ number -> number * 10 + 2))
                Define.Field ("counted", IntType, (fun _ _ -> countCall ()))
                Define.Field ("node", nodeType, (fun _ number -> number + 1))
                Define.Field ("nullableNode", Nullable nodeType, (fun _ number -> Some (number + 1)))
                Define.Field ("nodes", ListOf nodeType, (fun _ number -> [ number + 1; number + 2 ]))
                Define.Field ("pets", ListOf petType, (fun _ _ -> [ "Dog"; "Cat" ]))
            ]
    )

let private mutationType =
    Define.Object<int>(
        name = "Mutation",
        fields = [
            Define.Field (
                "change",
                nodeType,
                fun _ number ->
                    countCall () |> ignore
                    number
            )
        ]
    )

let private subscriptionType =
    Define.SubscriptionObject<int>(
        name = "Subscription",
        fields = [
            Define.SubscriptionField ("changed", nodeType, nodeType, "The node that is changed", [], (fun _ _ (number : int) -> Some number))
        ]
    )

let private config = { SchemaConfig.Default with Types = [ dogType; catType ] }

let private executor =
    Executor<int>(Schema (nodeType, mutationType, subscriptionType, config))

let private execute (query : string) (variables : struct (string * string)[]) =
    let variables =
        variables
        |> Seq.map (fun struct (name, json) -> KeyValuePair (name, JsonDocument.Parse(json).RootElement))
        |> ImmutableDictionary.CreateRange
    executor.AsyncExecute (query, getMockInputContext, data = 0, variables = variables)
    |> sync

let private toJson (data : obj) = JsonSerializer.Serialize (data, serializerOptions)

/// The data of the response, which shows at a glance the fields that each object was executed with
let private dataOf (response : GQLExecutionResult) =
    match response with
    | Direct (data, errors) ->
        Assert.Empty errors
        toJson data
    | response ->
        fail $"Expected a response with data only, but got\n%A{response}"
        ""

/// The data of the response, and each payload that followed it with the path it was delivered for
let private deliveriesOf (response : GQLExecutionResult) =
    match response with
    | Deferred (data, errors, deferred) ->
        Assert.Empty errors
        use observer = Observer.create deferred
        observer.WaitCompleted ()
        let payloads =
            observer.Received
            |> withoutCompleted
            |> Seq.map (
                function
                | DeferredResult (data, path) -> $"""%s{String.Join ("/", path)} %s{toJson data}"""
                | DeferredFragmentResult (ValueSome data, [], path, _) -> $"""%s{String.Join ("/", path)} %s{toJson data}"""
                | payload -> $"%A{payload}"
            )
            |> Seq.sort
        struct (toJson data, Array.ofSeq payloads)
    | response ->
        fail $"Expected a response with deferred payloads, but got\n%A{response}"
        struct ("", [||])

// Fields selected more than once

let selectionsOfOneField : TheoryData<string, string> =
    TheoryData<string, string> [|
        struct ("{ node { x } node { y } }", """{"node":{"x":11,"y":12}}""")
        struct ("{ node { y } node { x } }", """{"node":{"y":12,"x":11}}""")
        struct ("{ x x node { x x } }", """{"x":1,"node":{"x":11}}""")
        struct ("{ node { x } ... { node { y } } }", """{"node":{"x":11,"y":12}}""")
        struct ("{ ... { node { x } } node { y } }", """{"node":{"x":11,"y":12}}""")
        struct ("{ node { node { x } } node { node { y } } }", """{"node":{"node":{"x":21,"y":22}}}""")
        struct ("{ nodes { x } nodes { y } }", """{"nodes":[{"x":11,"y":12},{"x":21,"y":22}]}""")
        struct ("{ nullableNode { x } nullableNode { y } }", """{"nullableNode":{"x":11,"y":12}}""")
        struct ("{ pets { name } pets { home } }", """{"pets":[{"name":"Rex","home":"Kennel"},{"name":"Tom","home":"Sofa"}]}""")
        struct ("{ n: node { x } node { x } n: node { y } }", """{"n":{"x":11,"y":12},"node":{"x":11}}""")
        struct ("{ node { ...X } node { ...Y } } fragment X on Node { x } fragment Y on Node { y }", """{"node":{"x":11,"y":12}}""")
        struct ("{ node { ...X } node { ...X y } } fragment X on Node { x }", """{"node":{"x":11,"y":12}}""")
    |]

[<Theory>]
[<MemberData(nameof selectionsOfOneField)>]
let ``A field selected more than once is executed with everything selected under it`` (query : string) (expected : string) =
    Assert.Equal (expected, dataOf (execute query [||]))

[<Fact>]
let ``A field selected more than once is resolved once`` () =
    calls <- 0

    let data = dataOf (execute "mutation { change { x } change { y } }" [||])

    Assert.Equal ("""{"change":{"x":1,"y":2}}""", data)
    Assert.Equal (1, calls)

// Type conditions of nested fragments

let nestedTypeConditions : TheoryData<string, string> =
    TheoryData<string, string> [|
        struct ("{ pets { ... on Dog { name } } }", """{"pets":[{"name":"Rex"},{}]}""")
        struct ("{ pets { ... on Dog { ... { name } } } }", """{"pets":[{"name":"Rex"},{}]}""")
        struct ("{ pets { ... on Dog { ... on Pet { name } } } }", """{"pets":[{"name":"Rex"},{}]}""")
        struct ("{ pets { ... on Loud { ... on Pet { home } } } }", """{"pets":[{"home":"Kennel"},{}]}""")
        struct ("{ pets { ... on Pet { ... on Loud { volume } } } }", """{"pets":[{"volume":11},{}]}""")
        struct ("{ pets { ...D } } fragment D on Dog { ...P } fragment P on Pet { name }", """{"pets":[{"name":"Rex"},{}]}""")
        struct ("{ pets { home ... on Dog { ... { name } } } }", """{"pets":[{"home":"Kennel","name":"Rex"},{"home":"Sofa"}]}""")
        struct ("{ pets { ... on Dog { ... on Pet { ... on Cat { name } } } } }", """{"pets":[{},{}]}""")
    |]

[<Theory>]
[<MemberData(nameof nestedTypeConditions)>]
let ``A fragment selects only for the types that every fragment around it applies to`` (query : string) (expected : string) =
    Assert.Equal (expected, dataOf (execute query [||]))

let sameFragmentUnderSeveralTypes : TheoryData<string> =
    TheoryData<string> [|
        "{ pets { ... on Dog { ...N } ... on Cat { ...N } } } fragment N on Pet { name }"
        "{ pets { ... on Loud { ...N } ...N } } fragment N on Pet { name }"
        "{ pets { ... on Cat { ...M } ...N } } fragment M on Pet { ...N } fragment N on Pet { name }"
    |]

[<Theory>]
[<MemberData(nameof sameFragmentUnderSeveralTypes)>]
let ``A fragment spread under several types selects for each of them`` (query : string) =
    Assert.Equal ("""{"pets":[{"name":"Rex"},{"name":"Tom"}]}""", dataOf (execute query [||]))

// @skip and @include at any level

let excludedSelections : TheoryData<string, string> =
    TheoryData<string, string> [|
        struct ("{ node { x y @skip(if: true) } }", """{"node":{"x":11}}""")
        struct ("{ node { x y @skip(if: false) } }", """{"node":{"x":11,"y":12}}""")
        struct ("{ node { x y @include(if: false) } }", """{"node":{"x":11}}""")
        struct ("{ node { x y @include(if: true) } }", """{"node":{"x":11,"y":12}}""")
        struct ("{ node { x y @include(if: true) @skip(if: true) } }", """{"node":{"x":11}}""")
        struct ("{ node { x ... @skip(if: true) { y } } }", """{"node":{"x":11}}""")
        struct ("{ node { x ...Y @include(if: false) } } fragment Y on Node { y }", """{"node":{"x":11}}""")
        struct ("{ node { x ...Y } } fragment Y on Node { y @skip(if: true) }", """{"node":{"x":11}}""")
        struct ("{ node { x node @skip(if: true) { x } } }", """{"node":{"x":11}}""")
        struct ("{ node { x @skip(if: true) } }", """{"node":{}}""")
        struct ("{ nodes { x y @skip(if: true) } }", """{"nodes":[{"x":11},{"x":21}]}""")
        struct ("{ pets { name home @skip(if: true) } }", """{"pets":[{"name":"Rex"},{"name":"Tom"}]}""")
        struct ("{ pets { name ... on Dog @skip(if: true) { home } } }", """{"pets":[{"name":"Rex"},{"name":"Tom"}]}""")
    |]

[<Theory>]
[<MemberData(nameof excludedSelections)>]
let ``A selection that a directive excludes is not executed at any level`` (query : string) (expected : string) =
    Assert.Equal (expected, dataOf (execute query [||]))

[<Fact>]
let ``A nested field that a directive excludes is not resolved`` () =
    calls <- 0

    let data =
        dataOf (execute "query ($skip: Boolean!) { nodes { x counted @skip(if: $skip) } }" [| struct ("skip", "true") |])

    Assert.Equal ("""{"nodes":[{"x":11},{"x":21}]}""", data)
    Assert.Equal (0, calls)

let selectionsWithDifferentConditions : TheoryData<string, string, string, string> =
    let query (selections : string) = $"query ($a: Boolean!, $b: Boolean!) {{ %s{selections} }}"
    let objects = query "node @include(if: $a) { x } node @include(if: $b) { y }"
    let nested = query "node { node @include(if: $a) { x } node @include(if: $b) { y } }"
    let leaves = query "node { x @include(if: $a) x @include(if: $b) }"
    let spreads =
        query "node { ...X @include(if: $a) ...X @include(if: $b) }"
        + " fragment X on Node { x }"
    TheoryData<string, string, string, string> [|
        struct (objects, "true", "true", """{"node":{"x":11,"y":12}}""")
        struct (objects, "true", "false", """{"node":{"x":11}}""")
        struct (objects, "false", "true", """{"node":{"y":12}}""")
        struct (objects, "false", "false", "{}")
        struct (nested, "true", "true", """{"node":{"node":{"x":21,"y":22}}}""")
        struct (nested, "true", "false", """{"node":{"node":{"x":21}}}""")
        struct (nested, "false", "true", """{"node":{"node":{"y":22}}}""")
        struct (nested, "false", "false", """{"node":{}}""")
        struct (leaves, "true", "false", """{"node":{"x":11}}""")
        struct (leaves, "false", "true", """{"node":{"x":11}}""")
        struct (leaves, "false", "false", """{"node":{}}""")
        struct (spreads, "true", "false", """{"node":{"x":11}}""")
        struct (spreads, "false", "true", """{"node":{"x":11}}""")
        struct (spreads, "false", "false", """{"node":{}}""")
    |]

[<Theory>]
[<MemberData(nameof selectionsWithDifferentConditions)>]
let ``A field selected under several conditions is executed with the selections whose condition holds``
    (query : string)
    (a : string)
    (b : string)
    (expected : string)
    =
    Assert.Equal (expected, dataOf (execute query [| struct ("a", a); struct ("b", b) |]))

[<Theory>]
[<InlineData("mutation { first: change @skip(if: true) { counted } second: change { counted } first: change { counted } }")>]
[<InlineData("mutation ($skip: Boolean!) { first: change @skip(if: $skip) { counted } second: change { counted } first: change { counted } }")>]
let ``An excluded selection of a field does not decide when the field is executed`` (query : string) =
    calls <- 0

    let data = dataOf (execute query [| struct ("skip", "true") |])

    // The resolver of a mutation field is called right before the one of the field selected under it
    Assert.Equal ("""{"second":{"counted":2},"first":{"counted":4}}""", data)

[<Theory>]
[<InlineData("{ x x @live @skip(if: true) }")>]
[<InlineData("query ($skip: Boolean!) { x x @live @skip(if: $skip) }")>]
let ``An excluded selection of a field does not make the field live`` (query : string) =
    // The schema has no provider of live updates for the field, so it could not be executed as a live one
    Assert.Equal ("""{"x":1}""", dataOf (execute query [| struct ("skip", "true") |]))

[<Fact>]
let ``A condition that an execution middleware gives to a field decides whether the field is executed`` () =
    let excludeAliased =
        ExecutorMiddleware (
            execute =
                fun _ ctx next ->
                    let fields =
                        ctx.ExecutionPlan.Fields
                        |> List.map (fun field ->
                            if field.Ast.Alias.IsSome then
                                { field with Include = (fun _ -> Ok false) }
                            else
                                field
                        )
                    next { ctx with ExecutionPlan = { ctx.ExecutionPlan with Fields = fields } }
        )
    let executor = Executor<int>(Schema (nodeType, config = config), [ excludeAliased ])

    let response =
        executor.AsyncExecute ("{ x y aliased: y }", getMockInputContext, data = 0)
        |> sync

    Assert.Equal ("""{"x":1,"y":2}""", dataOf response)

// Variables of @skip and @include

[<Theory>]
[<InlineData("query ($skip: Boolean) { x @skip(if: $skip) }")>]
[<InlineData("query ($skip: Boolean) { node { x @skip(if: $skip) } }")>]
let ``A nullable variable without a default value is not allowed to exclude a selection`` (query : string) =
    match execute query [| struct ("skip", "true") |] with
    | RequestError errors ->
        let error = Assert.Single errors
        Assert.StartsWith ("A variable '$skip' can not be used in its reference.", error.Message, StringComparison.Ordinal)
    | response -> fail $"Expected a request error, but got\n%A{response}"

[<Theory>]
[<InlineData("query ($value: Boolean) { nullableNode @defer(if: $value) { x } }")>]
[<InlineData("query ($value: Boolean) { nodes @stream(if: $value) { x } }")>]
[<InlineData("query ($value: Int) { nodes @stream(initialCount: $value) { x } }")>]
let ``A nullable variable is allowed where the argument of the directive is nullable or has a default value`` (query : string) =
    match execute query [||] with
    | Deferred (_, errors, _) -> Assert.Empty errors
    | response -> fail $"Expected a response with deferred payloads, but got\n%A{response}"

[<Fact>]
let ``The variable of a directive is checked against the argument of the directive and not of its field`` () =
    let fieldType =
        Define.Object<obj>("Query", [ Define.Field ("field", IntType, [ Define.Input ("if", IntType) ], (fun ctx _ -> ctx.Arg "if")) ])
    let query = "query ($skip: Boolean!, $value: Int!) { field(if: $value) @skip(if: $skip) }"
    let variables =
        ImmutableDictionary.CreateRange [|
            KeyValuePair ("skip", JsonDocument.Parse("false").RootElement)
            KeyValuePair ("value", JsonDocument.Parse("7").RootElement)
        |]

    let response =
        Executor<obj>(Schema fieldType).AsyncExecute(query, getMockInputContext, variables = variables)
        |> sync

    Assert.Equal ("""{"field":7}""", dataOf response)

[<Theory>]
[<InlineData("query ($skip: Boolean = true) { counted x @skip(if: $skip) }")>]
[<InlineData("query ($skip: Boolean = true) { counted node { x @skip(if: $skip) } }")>]
[<InlineData("query ($skip: Boolean = true) { counted nullableNode { ... @skip(if: $skip) { x ... @skip(if: $skip) { y } } } }")>]
[<InlineData("query ($skip: Boolean = true) { counted node { ... @defer { x @skip(if: $skip) } } }")>]
let ``A directive that gets null instead of the default value of its variable fails the request before it is executed`` (query : string) =
    calls <- 0
    let metadata = Metadata.Empty.Add ("key", "value")
    let variables =
        ImmutableDictionary<string, JsonElement>.Empty.Add ("skip", JsonDocument.Parse("null").RootElement)

    let response =
        executor.AsyncExecute (query, getMockInputContext, data = 0, variables = variables, meta = metadata)
        |> sync

    match response with
    | RequestError errors ->
        let error = Assert.Single errors
        Assert.Equal ("Argument 'if' of directive '@skip' must not be null, but variable '$skip' is null.", error.Message)
    | response -> fail $"Expected a request error, but got\n%A{response}"
    Assert.Equal (0, calls)
    response.Metadata.TryFind<string> "key" |> equals (ValueSome "value")

[<Theory>]
[<InlineData("query ($skip: Boolean = true) { x y @skip(if: true) @include(if: $skip) }")>]
[<InlineData("query ($skip: Boolean = true) { x ... @include(if: false) { y @skip(if: $skip) } }")>]
let ``A directive is not evaluated for a selection that is excluded already`` (query : string) =
    Assert.Equal ("{\"x\":1}", dataOf (execute query [| struct ("skip", "null") |]))

// Deferred, streamed and deferred fragments of a field selected more than once

[<Fact>]
let ``A field that every selection defers is delivered later with everything selected under it`` () =
    let struct (data, payloads) =
        deliveriesOf (execute "{ x nullableNode @defer { x } nullableNode @defer { y } }" [||])

    Assert.Equal ("""{"x":1,"nullableNode":null}""", data)
    Assert.Equal<string>([| """nullableNode {"x":11,"y":12}""" |], payloads)

[<Theory>]
[<InlineData("{ nullableNode @defer { x } nullableNode { y } }")>]
[<InlineData("{ nullableNode { x } nullableNode @defer { y } }")>]
[<InlineData("{ ... { nullableNode @defer { x } } ... { nullableNode { y } } }")>]
[<InlineData("{ nullableNode @defer(label: \"first\") { x } nullableNode @defer(label: \"second\") { y } }")>]
let ``A field that some selection does not defer alike is delivered with its object`` (query : string) =
    Assert.Equal ("""{"nullableNode":{"x":11,"y":12}}""", dataOf (execute query [||]))

[<Fact>]
let ``A list that every selection streams is streamed with everything selected under it`` () =
    let struct (data, payloads) = deliveriesOf (execute "{ nodes @stream { x } nodes @stream { y } }" [||])

    Assert.Equal ("""{"nodes":[]}""", data)
    Assert.Equal<string>([| """nodes/0 [{"x":11,"y":12}]"""; """nodes/1 [{"x":21,"y":22}]""" |], payloads)

[<Fact>]
let ``A list that some selection does not stream is delivered with its object`` () =
    Assert.Equal ("""{"nodes":[{"x":11,"y":12},{"x":21,"y":22}]}""", dataOf (execute "{ nodes @stream { x } nodes { y } }" [||]))

[<Fact>]
let ``The deferred fragments of every selection of a field are delivered`` () =
    let query = "{ node { ... @defer { x } } node { ... @defer { y } ... @defer { node { x } } } }"

    let struct (data, payloads) = deliveriesOf (execute query [||])

    Assert.Equal ("""{"node":{}}""", data)
    Assert.Equal<string>([| """node {"node":{"x":21}}"""; """node {"x":11}"""; """node {"y":12}""" |], payloads)

[<Fact>]
let ``A deferred fragment delivers only what no selection of its field selects directly`` () =
    let query = "{ node { x } node { ... @defer { x y } } }"

    let struct (data, payloads) = deliveriesOf (execute query [||])

    Assert.Equal ("""{"node":{"x":11}}""", data)
    Assert.Equal<string>([| """node {"y":12}""" |], payloads)

let overlappingFragments : TheoryData<string, string[]> =
    TheoryData<string, string[]> [|
        // A field that the object selects is delivered with it, wherever else the field is selected
        struct ("{ node { x ... @defer { x ... @defer { x y } } } }", [| """node {"y":12}""" |])
        struct ("{ node { ... @defer { ...X y } ...X } } fragment X on Node { x }", [| """node {"y":12}""" |])
        struct ("{ node { ... @defer { ...X @defer y } ...X } } fragment X on Node { x }", [| """node {"y":12}""" |])
        // A field that a deferred fragment delivers is not delivered by the fragments nested in it
        struct ("{ node { x ... @defer { y ... @defer { y nodes { x } } } } }", [| """node {"nodes":[{"x":21},{"x":31}]}"""; """node {"y":12}""" |])
    |]

[<Theory>]
[<MemberData(nameof overlappingFragments)>]
let ``A field is delivered with the first delivery that selects it`` (query : string) (expected : string[]) =
    let struct (data, payloads) = deliveriesOf (execute query [||])

    Assert.Equal ("""{"node":{"x":11}}""", data)
    Assert.Equal<string>(expected, payloads)

[<Theory>]
[<InlineData("{ node { ...C } node { ...C } } fragment C on Node { ... @defer { counted } }")>]
[<InlineData("{ node { ...C @defer } node { ...C @defer } } fragment C on Node { counted }")>]
[<InlineData("{ node { ...C @defer ... @defer { x ...C @defer } ... @defer { y ...C @defer } } } fragment C on Node { counted }")>]
[<InlineData("query ($a: Boolean!, $b: Boolean!) { node { ...C @include(if: $a) ...C @include(if: $b) } } fragment C on Node { ... @defer { counted } }")>]
[<InlineData("query ($a: Boolean!, $b: Boolean!) { node { ...C @defer(if: $a) ...C @defer(if: $b) } } fragment C on Node { counted }")>]
let ``A deferred fragment that an object holds several times is resolved and delivered once`` (query : string) =
    calls <- 0

    let struct (data, payloads) =
        deliveriesOf (execute query [| struct ("a", "true"); struct ("b", "true") |])

    Assert.Equal ("""{"node":{}}""", data)
    Assert.Single (payloads |> Seq.filter _.Contains("counted", StringComparison.Ordinal))
    |> equals """node {"counted":1}"""
    Assert.Equal (1, calls)

[<Theory>]
[<InlineData("true", "false")>]
[<InlineData("false", "true")>]
[<InlineData("false", "false")>]
let ``A fragment that some spread does not defer is delivered with its object`` (a : string) (b : string) =
    let query =
        "query ($a: Boolean!, $b: Boolean!) { node { ...X @defer(if: $a) ...X @defer(if: $b) } } fragment X on Node { x }"

    Assert.Equal ("""{"node":{"x":11}}""", dataOf (execute query [| struct ("a", a); struct ("b", b) |]))

[<Theory>]
[<InlineData("{ node { x @skip(if: true) ... @defer { x } } }")>]
[<InlineData("query ($skip: Boolean!) { node { x @skip(if: $skip) ... @defer { x } } }")>]
[<InlineData("query ($skip: Boolean!) { node { ...X @skip(if: $skip) ...X @defer } } fragment X on Node { x }")>]
let ``A deferred fragment delivers a field whose direct selection is excluded`` (query : string) =
    let struct (data, payloads) = deliveriesOf (execute query [| struct ("skip", "true") |])

    Assert.Equal ("""{"node":{}}""", data)
    Assert.Equal<string>([| """node {"x":11}""" |], payloads)

[<Theory>]
[<InlineData("{ node { node { x } ... @defer @skip(if: true) { node { y } } } }")>]
[<InlineData("query ($skip: Boolean!) { node { node { x } ... @defer @skip(if: $skip) { node { y } } } }")>]
[<InlineData("query ($skip: Boolean!) { node { node { x } ... @defer { node { y @skip(if: $skip) } } } }")>]
let ``What an excluded part of a deferred fragment selects under a field of the object is not executed`` (query : string) =
    Assert.Equal ("""{"node":{"node":{"x":21}}}""", dataOf (execute query [| struct ("skip", "true") |]))

[<Fact>]
let ``An excluded field of a deferred fragment is not delivered`` () =
    let struct (data, payloads) =
        deliveriesOf (execute "{ node { ... @defer { x y @skip(if: true) } } }" [||])

    Assert.Equal ("""{"node":{}}""", data)
    Assert.Equal<string>([| """node {"x":11}""" |], payloads)

// Subscriptions

[<Fact>]
let ``The root field of a subscription selected more than once delivers everything selected under it`` () =
    match execute "subscription { changed { x } changed { y } }" [||] with
    | Stream events ->
        use observer = Observer.create events

        config.SubscriptionProvider.Publish<int> "changed" 1

        observer.WaitForItem ()
        match Assert.Single observer.Received with
        | SubscriptionResult data -> Assert.Equal ("""{"changed":{"x":11,"y":12}}""", toJson data)
        | event -> fail $"Expected the data of the event, but got\n%A{event}"
    | response -> fail $"Expected the events of the subscription, but got\n%A{response}"

[<Fact>]
let ``A subscription whose root field a directive excludes fails`` () =
    match execute "subscription ($skip: Boolean!) { changed @skip(if: $skip) { x } }" [| struct ("skip", "true") |] with
    | RequestError errors ->
        let error = Assert.Single errors
        Assert.Equal (
            "A subscription operation must select exactly one root field, but `@skip` or `@include` excludes it.",
            error.Message
        )
    | response -> fail $"Expected a request error, but got\n%A{response}"
