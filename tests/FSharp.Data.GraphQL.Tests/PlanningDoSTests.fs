module FSharp.Data.GraphQL.Tests.PlanningDoSTests

open System
open System.Collections.Immutable
open System.Text
open System.Text.Json
open System.Text.Json.Serialization
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Server.Middleware
open FSharp.Data.GraphQL.Types

/// A value of the test schemas, resolved as the object type named by its Type
type Node = { Type : string; Id : string; Child : Node voption; Items : Node list }

#nowarn "40"

/// The interface Node, whose field child returns the interface itself
let private nodeInterface () : InterfaceDef<Node> =
    let rec nodeType : InterfaceDef<Node> =
        DefineRec.Interface<Node>("Node", (fun () -> [ Define.Field ("id", StringType); Define.Field ("child", Nullable nodeType) ]))
    nodeType

#warnon "40"

/// An object type implementing the interface, whose field child returns the given type and whose field items lists nodes
let private implementation (nodeType : InterfaceDef<Node>) (childType : OutputDef<Node option>) (name : string) =
    Define.Object<Node>(
        name = name,
        isTypeOf =
            (fun value ->
                match value with
                | :? Node as node -> String.Equals (node.Type, name, StringComparison.Ordinal)
                | _ -> false
            ),
        interfaces = [ nodeType ],
        fields = [
            Define.Field ("id", StringType, (fun _ node -> node.Id))
            Define.Field ("child", childType, (fun _ node -> node.Child |> ValueOption.toOption))
            Define.Field ("items", ListOf nodeType, (fun _ node -> node.Items :> Node seq))
        ]
    )

let private schemaOf (nodeType : InterfaceDef<Node>) (implementations : ObjectDef<Node> list) (root : Node) =
    let queryType =
        Define.Object<obj>(
            "Query",
            [
                Define.Field ("node", Nullable nodeType, (fun _ _ -> Some root))
                Define.Field ("hello", StringType, (fun _ _ -> "world"))
            ]
        )
    let config = {
        SchemaConfig.Default with
            Types = implementations |> Seq.cast<NamedDef> |> List.ofSeq
    }
    Schema (queryType, config = config)

let private root = {
    Type = "A"
    Id = "1"
    Child =
        ValueSome {
            Type = "B"
            Id = "2"
            Child = ValueSome { Type = "C"; Id = "3"; Child = ValueNone; Items = [] }
            Items = []
        }
    Items = []
}

/// Node implemented by A, B and C, whose field child returns Node, with the given node as the root; a new schema each
/// time, because a middleware may change the schema of its executor
let private nodeSchemaWith (root : Node) =
    let nodeType = nodeInterface ()
    let implementations =
        [ "A"; "B"; "C" ]
        |> List.map (implementation nodeType (Nullable nodeType))
    schemaOf nodeType implementations root

let private nodeSchema () = nodeSchemaWith root

let private executor = Executor (nodeSchema ())

/// Node implemented by A0 to A3, whose field child returns B0 to B3, and by B0 to B3, whose field child returns Node,
/// with the given node as the root
let private covariantSchema (root : Node) =
    let nodeType = nodeInterface ()
    let bTypes = [ for i in 0..3 -> implementation nodeType (Nullable nodeType) $"B%i{i}" ]
    let aTypes =
        bTypes
        |> List.mapi (fun i bType -> implementation nodeType (Nullable bType) $"A%i{i}")
    schemaOf nodeType [ yield! aTypes; yield! bTypes ] root

let private covariantExecutor = Executor (covariantSchema root)

let private noVariables = ImmutableDictionary<string, JsonElement>.Empty

/// Generous enough for slow CI machines, yet far below the minutes or hours that a quadratic or exponential planning takes
let private timeout = TimeSpan.FromSeconds 10.0

let private planIsolated (executor : Executor<obj>) (query : string) =
    match runOnSmallStack timeout (fun () -> executor.CreateExecutionPlan query) with
    | Ok plan -> plan
    | Error (struct (_, errors)) ->
        let messages =
            errors
            |> List.map _.Message
            |> String.concat Environment.NewLine
        failwith $"Expected an execution plan, but the document was rejected:%s{Environment.NewLine}%s{messages}"

/// Plans the first operation of the document without validating it, so that the document can exceed the limits of validation
let private planWithoutValidation (schema : #ISchema) (document : string) =
    let ast = Parser.parse document
    let operation =
        ast.Definitions
        |> List.pick (function
            | OperationDefinition operation -> Some operation
            | _ -> None
        )
    let context : PlanningContext = {
        Schema = schema :> ISchema
        RootDef = schema.Query
        Document = ast
        Operation = operation
        DocumentId = 0
        Metadata = Metadata.Empty
    }
    runOnSmallStack timeout (fun () -> Planning.planOperation context)

let private executeIsolated (executor : Executor<obj>) (plan : ExecutionPlan) (variables : ImmutableDictionary<string, JsonElement>) =
    runOnSmallStack timeout (fun () ->
        executor.AsyncExecute (plan, getMockInputContext, variables = variables)
        |> sync
    )

/// The field nested to the depth, with the selection at the bottom
let private nestedAround (depth : int) (field : string) (bottom : string) =
    let document = StringBuilder ()
    for _ in 1..depth do
        document.Append $" %s{field} {{" |> ignore
    document.Append bottom |> ignore
    for _ in 1..depth do
        document.Append " }" |> ignore
    document.ToString ()

/// The field nested to the depth, selecting id at the bottom
let private nestedChain (depth : int) (field : string) = nestedAround depth field " id"

/// The node field with the field nested to the depth under it
let private nestedUnderNode (depth : int) (field : string) = $"{{ node {{%s{nestedChain depth field} }} }}"

[<Fact>]
let ``Planning fields nested under an interface completes quickly`` () =
    // Each level is planned for every implementation of the interface: 3^30 plans without reusing them
    let plan = planIsolated executor (nestedUnderNode 30 "child")
    plan.Fields |> List.map _.Identifier |> equals [ "node" ]

[<Fact>]
let ``Planning fields nested under covariant implementations with directives completes quickly`` () =
    // The implementations return different types, so each plans the next level with includers of its own unless
    // the includers built for the same directives are reused: 4^12 plans
    let plan = planIsolated covariantExecutor (nestedUnderNode 24 "child @include(if: true)")
    plan.Fields |> List.map _.Identifier |> equals [ "node" ]

[<Fact>]
let ``Plans reused for the implementations of an interface execute correctly`` () =
    let query = "{ node { id child { id child { id __typename ... on C { leaf: id } } } } }"
    let result = executor.AsyncExecute (query, getMockInputContext) |> sync
    let expected =
        NameValueLookup.ofList [
            "node",
            upcast
                NameValueLookup.ofList [
                    "id", upcast "1"
                    "child",
                    upcast
                        NameValueLookup.ofList [
                            "id", upcast "2"
                            "child", upcast NameValueLookup.ofList [ "id", upcast "3"; "__typename", upcast "C"; "leaf", upcast "3" ]
                        ]
                ]
        ]
    ensureDirect result
    <| fun data errors ->
        empty errors
        data |> equals (upcast expected)

[<Fact>]
let ``Planning a nested selection selected twice under an interface completes quickly`` () =
    // Merging the two plans walks the plans they share once for every implementation at every level: 3^20 merges
    let chain = nestedChain 20 "child"
    let throughFragment = planIsolated executor $"{{ node {{%s{chain} ... on Node {{%s{chain} }} }} }}"
    let twice = planIsolated executor $"{{ node {{%s{chain}%s{chain} }} }}"
    throughFragment.Fields
    |> List.map _.Identifier
    |> equals [ "node" ]
    twice.Fields |> List.map _.Identifier |> equals [ "node" ]

[<Fact>]
let ``Executing fragments deferred conditionally on a variable completes quickly when the variable disables them`` () =
    // A disabled fragment is merged into the selection of its object when the object is executed, so merging two
    // fragments that select the same nested fields must not be exponential either
    let chain = nestedChain 20 "child"
    let plan =
        planIsolated executor $"query Q($f: Boolean!) {{ node {{ ... @defer(if: $f) {{%s{chain} }} ... @defer(if: $f) {{%s{chain} }} }} }}"
    let variables = noVariables.Add ("f", JsonDocument.Parse("false").RootElement)
    let result = executeIsolated executor plan variables
    let expected =
        NameValueLookup.ofList [
            "node",
            upcast
                NameValueLookup.ofList [
                    "child", upcast NameValueLookup.ofList [ "child", upcast NameValueLookup.ofList [ "child", null ] ]
                ]
        ]
    ensureDirect result
    <| fun data errors ->
        empty errors
        data |> equals (upcast expected)

/// The fields that the plan of the only field of a selection set has for an object of the type A
let private fieldsUnder (fields : ExecutionInfo list) =
    match Assert.Single(fields).Kind with
    | ResolveAbstraction typeFields -> typeFields["A"]
    | kind -> failwith $"Expected the plan of an interface, but got %A{kind}"

[<Fact>]
let ``Planning a field selected many times with different selections completes quickly`` () =
    // Merging the selections of the field one after another copies its growing selection set every time
    let count = 20_000
    let aliases = [ for i in 1..count -> $"x%i{i}" ]
    let selectedWith (wrap : string -> string) =
        aliases
        |> Seq.map (fun alias -> wrap $"{{ %s{alias}: id }}")
        |> String.concat " "
    let schema = nodeSchema ()

    let underInterface = selectedWith (fun selection -> $"child %s{selection}")
    let plan = planWithoutValidation schema $"{{ node {{ %s{underInterface} }} }}"
    plan.Fields
    |> fieldsUnder
    |> fieldsUnder
    |> List.map _.Identifier
    |> equals aliases

    let underObject = selectedWith (fun selection -> $"... {{ node %s{selection} }}")
    let plan = planWithoutValidation schema $"{{ %s{underObject} }}"
    plan.Fields
    |> fieldsUnder
    |> List.map _.Identifier
    |> equals aliases

/// The field child nested to the depth, selecting id at the bottom, with the selection of one level under a type condition
let private chainWithCondition (depth : int) (conditionLevel : int) =
    let rec selectionAt (level : int) =
        if level = depth then
            "id"
        else
            let field = $"child {{ %s{selectionAt (level + 1)} }}"
            if level = conditionLevel then $"... on A {{ %s{field} }}" else field
    selectionAt 0

let private planIsTooLarge =
    $"The operation is too complex: its plan needs more than %i{DocumentLimitsDefaults.MaxPlannedFields} fields. Select fewer fields on interfaces and unions, or nest fewer type conditions."

/// Plans a valid document whose plan holds too many fields, which takes far less than the timeout
let private rejectedPlanErrors (executor : Executor<obj>) (query : string) =
    match runOnSmallStack timeout (fun () -> executor.CreateExecutionPlan query) with
    | Ok _ -> failwith "Expected the plan to be too large, but it was made"
    | Error (struct (_, errors)) -> errors

[<Fact>]
let ``Planning a field selected under type conditions at many levels is rejected`` () =
    // Whether each level is of the type of its condition decides which of the selections are merged under it, so the plan
    // has 2^40 different selection sets
    let depth = 40
    let chains = String.Join (" ", Seq.init depth (chainWithCondition depth))
    let error = rejectedPlanErrors executor $"{{ node {{ %s{chains} }} }}" |> Assert.Single
    Assert.Equal (planIsTooLarge, error.Message)
    match error.Extensions with
    | Include extensions -> Assert.Equal (box ErrorKind.Validation, extensions[CustomErrorFields.Kind])
    | Skip -> fail "Expected the kind of the error among its extensions"

[<Fact>]
let ``Planning many fields of an interface with many implementations is rejected`` () =
    // Every field is planned for each of the implementations
    let nodeType = nodeInterface ()
    let implementations = [ for i in 1..50 -> implementation nodeType (Nullable nodeType) $"T%i{i}" ]
    let executor = Executor (schemaOf nodeType implementations root)
    let fields = String.Join (" ", Seq.init 10_000 (fun i -> $"a%i{i}: id"))
    let error = rejectedPlanErrors executor $"{{ node {{ %s{fields} }} }}" |> Assert.Single
    Assert.Equal (planIsTooLarge, error.Message)

[<Theory>]
[<InlineData("{0}")>]
[<InlineData("id ... @defer {{ {0} }}")>]
let ``An operation is rejected when merging the fragments that a variable disables makes its plan too large`` (selectionFormat : string) =
    // Each fragment is planned on its own, so the selections are merged only when the variable disables the fragments. Nothing is
    // executed then, whichever object or deferred fragment holds the fragments
    let depth = 40
    let fragments =
        String.Join (" ", Seq.init depth (fun level -> $"... @defer(if: $f) {{ %s{chainWithCondition depth level} }}"))
    let selection = String.Format (selectionFormat, fragments)
    let plan = planIsolated executor $"query Q($f: Boolean!) {{ node {{ %s{selection} }} }}"
    let plan = { plan with Metadata = plan.Metadata.Add ("key", "value") }
    let variables = noVariables.Add ("f", JsonDocument.Parse("false").RootElement)
    let result = executeIsolated executor plan variables
    ensureRequestError result
    <| fun errors ->
        let error = Assert.Single errors
        Assert.Equal (planIsTooLarge, error.Message)
        match error.Extensions with
        | Include extensions -> Assert.Equal (box ErrorKind.Validation, extensions[CustomErrorFields.Kind])
        | Skip -> fail "Expected the kind of the error among its extensions"
    result.Metadata.TryFind<string> "key" |> equals (ValueSome "value")

/// Fragments that spread the next one twice, each time under another condition, with the selection at the end of the chain
let private conditionalChain (depth : int) (typeName : string) (bottom : string) =
    let fragments =
        Seq.init depth (fun level -> $"fragment F%i{level} on %s{typeName} {{ ...F%i{level + 1} @include(if: $a) ...F%i{level + 1} @include(if: $b) }}")
    String.Join (" ", fragments)
    + $" fragment F%i{depth} on %s{typeName} {{ %s{bottom} }}"

[<Fact>]
let ``Planning fragments that apply to none of the possible types completes quickly`` () =
    // Every level doubles the number of fragments to read, which select nothing, as no value is both an A and a B
    let query =
        "query ($a: Boolean!, $b: Boolean!) { node { id ... on A { ... on Node { ... on B { ...F0 } } } } } "
        + conditionalChain 100 "Node" "id"
    let plan = planWithoutValidation (nodeSchema ()) query
    plan.Fields
    |> fieldsUnder
    |> List.map _.Identifier
    |> equals [ "id" ]

[<Fact>]
let ``Planning fragments that select nothing is rejected when there are too many of them`` () =
    // Every level doubles the number of fragments to read, and the last one selects nothing for the type that they apply to
    let query =
        "query ($a: Boolean!, $b: Boolean!) { node { id ... on A { ...F0 } } } "
        + conditionalChain 100 "Node" "... on B { id }"
    let error =
        Assert.Throws<AggregateException>(fun () -> planWithoutValidation (nodeSchema ()) query |> ignore)
    let planningError = Assert.IsType<Planning.PlanTooLargeException>(error.GetBaseException ())
    Assert.Equal (planIsTooLarge, planningError.Message)

/// Deferred fragments that defer the next one twice, each selecting a field of its own
let private deferredChain (depth : int) =
    let fragments =
        Seq.init depth (fun level ->
            $"fragment F%i{level} on Node {{ a%i{level}: id ...F%i{level + 1} @defer(if: $f) ... {{ ...F%i{level + 1} @defer(if: $f, label: \"l%i{level}\") }} }}"
        )
    "query Q($f: Boolean!) { node { ...F0 @defer(if: $f) } } "
    + String.Join (" ", fragments)
    + $" fragment F%i{depth} on Node {{ a%i{depth}: id }}"

[<Fact>]
let ``Deferred fragments that defer the next ones several times are planned and delivered quickly`` () =
    // Every level doubles the number of ways to the last fragment, which is planned and delivered once all the same
    let depth = 60
    let plan = planWithoutValidation (nodeSchema ()) (deferredChain depth)
    let variables = noVariables.Add ("f", JsonDocument.Parse("true").RootElement)
    let result = executeIsolated executor plan variables
    ensureDeferred result
    <| fun data errors deferred ->
        empty errors
        Assert.Empty (data["node"] :?> Output)
        use sub = Observer.create deferred
        sub.WaitCompleted ()
        sub.Received
        |> Seq.filter _.IsDeferredFragmentResult
        |> Seq.length
        |> equals (depth + 1)

[<Fact>]
let ``Deferred fragments that a variable disables at every level are merged quickly`` () =
    let depth = 60
    let plan = planWithoutValidation (nodeSchema ()) (deferredChain depth)
    let variables = noVariables.Add ("f", JsonDocument.Parse("false").RootElement)
    let result = executeIsolated executor plan variables
    ensureDirect result
    <| fun data errors ->
        empty errors
        (data["node"] :?> Output).Keys
        |> Seq.sort
        |> Seq.toArray
        |> equals (Array.init (depth + 1) (fun level -> $"a%i{level}") |> Array.sort)

[<Theory>]
[<InlineData("child")>]
[<InlineData("...")>]
[<InlineData("... on Node")>]
let ``Conditions at every level of the deepest document are applied on a small stack`` (selection : string) =
    // The condition of a fragment is a part of those of the fragments nested in it
    let depth = DocumentLimitsDefaults.MaxNestingDepth - 2
    let nested = nestedAround depth $"%s{selection} @include(if: $a) @skip(if: $b)" " id"
    let plan = planIsolated executor $"query Q($a: Boolean!, $b: Boolean!) {{ node {{ first: id%s{nested} }} }}"
    let variables =
        noVariables.Add("a", JsonDocument.Parse("true").RootElement).Add ("b", JsonDocument.Parse("false").RootElement)
    let result = executeIsolated executor plan variables
    ensureDirect result <| fun _ errors -> empty errors

[<Fact>]
let ``Planning many aliased fields completes quickly`` () =
    // Searching the fields planned so far for every field is quadratic in the number of fields
    let fields =
        [ for i in 0..99_999 -> $"a%i{i}: hello" ]
        |> String.concat " "
    let plan = planWithoutValidation (nodeSchema ()) $"{{ %s{fields} }}"
    plan.Fields |> List.length |> equals 100_000

[<Fact>]
let ``Planning many deferred fragments completes quickly`` () =
    // Appending every deferred fragment to the fields planned so far is quadratic in the number of fragments
    let fragments =
        [ for i in 0..49_999 -> $"... @defer {{ d%i{i}: hello }}" ]
        |> String.concat " "
    let plan = planWithoutValidation (nodeSchema ()) $"{{ hello %s{fragments} }}"
    plan.Fields |> List.length |> equals 50_001

[<Fact>]
let ``Executing many fields completes quickly`` () =
    // Collecting the fields of an object one after another is quadratic in the number of fields
    let fields =
        [ for i in 0..99_999 -> $"a%i{i}: hello" ]
        |> String.concat " "
    let plan = planWithoutValidation (nodeSchema ()) $"{{ %s{fields} }}"
    let result = executeIsolated executor plan noVariables
    ensureDirect result
    <| fun data errors ->
        empty errors
        data.Count |> equals 100_000

[<Fact>]
let ``Query weight middleware measures fields nested under an interface quickly`` () =
    // The middleware walked the plan as a tree, visiting the plans shared by the implementations once per path to them
    let executor = Executor (nodeSchema (), [ Define.QueryWeightMiddleware (1000.0, true) ])
    let plan = planIsolated executor (nestedUnderNode 25 "child")
    let result = executeIsolated executor plan noVariables
    ensureDirect result <| fun _ errors -> empty errors
    result.Metadata.TryFind<float> "queryWeight"
    |> equals (ValueSome 0.0)

[<Fact>]
let ``Object list filter middleware collects the filters under an interface quickly`` () =
    // The middleware walked the plan as a tree, visiting the plans shared by the implementations once per path to them
    let executor = Executor (nodeSchema (), [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
    let chain = nestedChain 25 "child"
    let plan =
        planIsolated executor $"{{ node {{%s{chain} ... on A {{ items(filter: {{ id: 1 }}) {{ id }} }} }} }}"
    let result = executeIsolated executor plan noVariables
    ensureDirect result <| fun _ errors -> empty errors
    result.Metadata.TryFind<ObjectListFilters> "filters"
    |> wantValueSome
    |> Seq.map (fun (KeyValue (path, _)) -> path |> List.map string)
    |> List.ofSeq
    |> equals [ [ "node"; "items" ] ]

[<Fact>]
let ``Object list filter middleware collects the filters under covariant implementations quickly`` () =
    // The implementations return different types, so the plans under them differ while their paths are the same:
    // walking every plan under every path to it multiplies the walks by about 5 at every level
    let executor =
        Executor (covariantSchema { root with Type = "A0"; Child = ValueNone }, [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
    let chain = nestedAround 20 "child" " ... on B0 { items(filter: { id: 1 }) { id } }"
    let plan = planIsolated executor $"{{ node {{%s{chain} }} }}"
    let result = executeIsolated executor plan noVariables
    ensureDirect result <| fun _ errors -> empty errors
    result.Metadata.TryFind<ObjectListFilters> "filters"
    |> wantValueSome
    |> Seq.map (fun (KeyValue (path, _)) -> path |> List.map string)
    |> List.ofSeq
    |> equals [ [ yield "node"; yield! List.replicate 20 "child"; yield "items" ] ]

[<Fact>]
let ``Object list filter middleware collects many filters nested deeply quickly`` () =
    // Hashing the whole path of every filter at every level takes time quadratic in the nesting. The document has more
    // selections than validation allows, so it is planned without validation
    let schema = nodeSchema ()
    let executor = Executor (schema, [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
    let lists =
        [ for i in 0..23_999 -> $"l%i{i}: items(filter: {{ id: 1 }}) {{ id }}" ]
        |> String.concat " "
    let chain = nestedAround 120 "child" $" ... on A {{ %s{lists} }}"
    let plan = planWithoutValidation schema $"{{ node {{%s{chain} }} }}"
    let result = executeIsolated executor plan noVariables
    ensureDirect result <| fun _ errors -> empty errors
    let filters = result.Metadata.TryFind<ObjectListFilters> "filters" |> wantValueSome
    filters.Count |> equals 24_000

[<Fact>]
let ``Object list filter middleware reports the first filter of a list field filtered differently under different types`` () =
    // The filters are reported by path, and the field has the same path under both types. In the second document, the
    // plan of A's child is reached again under C after the merged plan of B's child, whose last filter is the second one
    let filtersOf (query : string) =
        let executor = Executor (nodeSchema (), [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
        let result = executeIsolated executor (planIsolated executor query) noVariables
        ensureDirect result <| fun _ errors -> empty errors
        result.Metadata.TryFind<ObjectListFilters> "filters"
        |> wantValueSome
        |> Seq.map (fun (KeyValue (path, filter)) -> path |> List.map string, filter)
        |> List.ofSeq
    filtersOf "{ node { ... on A { items(filter: { id: 1 }) { id } } ... on B { items(filter: { id: 2 }) { id } } } }"
    |> equals [ [ "node"; "items" ], Equals ({ FieldName = "id"; Value = 1L }, null) ]
    filtersOf
        "{ node { child { ... on A { items(filter: { id: 1 }) { id } } } ... on B { child { ... on C { items(filter: { id: 2 }) { id } } } } } }"
    |> equals [ [ "node"; "child"; "items" ], Equals ({ FieldName = "id"; Value = 1L }, null) ]

[<Fact>]
let ``Object list filter middleware reports no filter for a variable that is null or omitted`` () =
    // A nullable variable that the request omits or sets to null holds null, which is no filter, and must not take the
    // place of the filter that the list field has under another type, as the field has the same path under both
    let filtersOf (query : string) (variables : ImmutableDictionary<string, JsonElement>) =
        let executor = Executor (nodeSchema (), [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
        let result = executeIsolated executor (planIsolated executor query) variables
        ensureDirect result <| fun _ errors -> empty errors
        result.Metadata.TryFind<ObjectListFilters> "filters"
        |> wantValueSome
        |> Seq.map (fun (KeyValue (path, filter)) -> path |> List.map string, filter)
        |> List.ofSeq
    let nullVariable = noVariables.Add ("f", JsonDocument.Parse("null").RootElement)
    for variables in [ noVariables; nullVariable ] do
        filtersOf "query ($f: ObjectListFilter) { node { ... on A { items(filter: $f) { id } } } }" variables
        |> equals []
        filtersOf
            "query ($f: ObjectListFilter) { node { ... on A { items(filter: $f) { id } } ... on B { items(filter: { id: 2 }) { id } } } }"
            variables
        |> equals [ [ "node"; "items" ], Equals ({ FieldName = "id"; Value = 2L }, null) ]

[<Fact>]
let ``Object list filter middleware accepts a deferred fragment at the root`` () =
    // The entry of a deferred fragment at the root has no field of the document, whose name the middleware read
    let executor = Executor (nodeSchema (), [ Define.ObjectListFilterMiddleware<Node, Node>(true) ])
    let plan = planIsolated executor "{ ... @defer { hello } }"
    let result = executeIsolated executor plan noVariables
    ensureDeferred result <| fun _ errors _ -> empty errors
    result.Metadata.TryFind<ObjectListFilters> "filters"
    |> wantValueSome
    |> empty

[<Fact>]
let ``Executing fragments deferred conditionally on a variable in the objects of a list completes quickly when the variable disables them`` () =
    // A disabled fragment is merged into the selection of every object executed, so merging the fields of the
    // fragments again for each object of a list multiplies the time by the number of objects
    let items = [ for i in 1..1_000 -> { Type = "B"; Id = string i; Child = ValueNone; Items = [] } ]
    let executor = Executor (nodeSchemaWith { root with Items = items })
    let aliases = String.Join (" ", Seq.init 2_000 (fun i -> $"a%i{i}: id"))
    let fragments = "... @defer(if: $f) { child { ...Big } } ... @defer(if: $f) { child { ...Big } }"
    let plan =
        planIsolated
            executor
            $"query Q($f: Boolean!) {{ node {{ ... on A {{ items {{ %s{fragments} }} }} }} }} fragment Big on Node {{ %s{aliases} }}"
    let variables = noVariables.Add ("f", JsonDocument.Parse("false").RootElement)
    let result = executeIsolated executor plan variables
    ensureDirect result
    <| fun data errors ->
        empty errors
        let node = data["node"] :?> Output
        node["items"] :?> obj seq
        |> Seq.map (fun item -> (item :?> Output)["child"])
        |> List.ofSeq
        |> equals (List.replicate 1_000 null)

[<Fact>]
let ``Merging the plans of a field selected under many different concrete types completes quickly`` () =
    // Each plan holds the fields of another concrete type, as when a field is selected in fragments on thousands of the
    // implementations of an interface. Looking every type up in every plan again takes time quadratic in their number
    let count = 40_000
    let kinds = [ for i in 0 .. count - 1 -> ResolveAbstraction (Map.ofList [ $"T%i{i}", [] ]) ]
    let merger = Planning.PlanMerger (Planning.PlanBudget DocumentLimitsDefaults.MaxPlannedFields)
    match runOnSmallStack timeout (fun () -> merger.MergeKinds ("node", kinds)) with
    | ResolveAbstraction typeFields -> typeFields.Count |> equals count
    | other -> fail $"Expected the plans to merge into the plan of an abstraction, but they merged into %A{other}"

[<Fact>]
let ``Query weight middleware adds only the weights of the fields of a deferred fragment`` () =
    // A deferred fragment is no field: the field whose selection set holds it is resolved, and weighed, once
    let xType =
        Define.Object<obj>(
            "X",
            [
                Define.Field ("id", StringType, (fun _ _ -> "x"))
                Define.Field("heavy", StringType, (fun _ _ -> "x")).WithQueryWeight 2.0
            ]
        )
    let holderType =
        Define.Interface<obj>("Holder", [ Define.Field ("id", StringType); Define.Field ("child", xType) ])
    let holder (name : string) (weight : float) =
        Define.Object<obj>(
            name,
            [
                Define.Field ("id", StringType, (fun _ _ -> name))
                Define.Field("child", xType, (fun _ value -> value)).WithQueryWeight weight
            ],
            interfaces = [ holderType ],
            isTypeOf = (fun _ -> String.Equals (name, "B", StringComparison.Ordinal))
        )
    let queryType =
        Define.Object<obj>("Query", [ Define.Field ("node", holderType, (fun _ value -> value)) ])
    let schema =
        Schema (queryType, config = { SchemaConfig.Default with Types = [ holder "A" 1.0; holder "B" 5.0 ] })
    let executor = Executor (schema, [ Define.QueryWeightMiddleware (10.0, true) ])
    let result =
        executor.AsyncExecute ("{ node { child { id ... @defer { heavy } } } }", getMockInputContext, data = obj ())
        |> sync
    ensureDeferred result <| fun _ errors _ -> empty errors
    // The weights of A's child, 1, and of B's child, 5, and those of the fields that the deferred fragments deliver, 2 each
    result.Metadata.TryFind<float> "queryWeight"
    |> equals (ValueSome 10.0)
