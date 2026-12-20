// Some of the documents below are ported from the tests of Hot Chocolate
// (MIT License, Copyright (c) 2018 - present ChilliCream Inc.)
// and of Apollo Server (MIT License, Copyright (c) 2016-2020 Apollo Graph, Inc.).
/// The limits of the selections and of the nesting of a document, which count its fragments wherever they are spread
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.DocumentSizeTests

open System
open System.Text
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

let private tooManySelections limit = $"The document recursively requests too many selections (more than %i{limit})."

let private nestedTooDeeply limit =
    $"The document is nested too deeply once fragment spreads are inlined (more than %i{limit} levels)."

/// The operation, followed by the fragments F0 to F(levels - 1) that each spread the next fragment twice, and F(levels)
let private fragmentBomb (operation : string) (levels : int) =
    // A fragment takes about 50 characters
    let document = StringBuilder (operation.Length + (levels + 1) * 50)
    document.AppendLine operation |> ignore
    for i in 0 .. levels - 1 do
        document.AppendLine $"fragment F%i{i} on Query {{ ...F%i{i + 1} ...F%i{i + 1} }}"
        |> ignore
    document.AppendLine $"fragment F%i{levels} on Query {{ a }}"
    |> ignore
    document.ToString ()

/// The operation, followed by the fragments F0 to F(length - 1) that each spread the next fragment once, and F(length)
let private fragmentChain (operation : string) (length : int) =
    // A fragment takes about 40 characters
    let document = StringBuilder (operation.Length + (length + 1) * 40)
    document.AppendLine operation |> ignore
    for i in 0 .. length - 1 do
        document.AppendLine $"fragment F%i{i} on Query {{ ...F%i{i + 1} }}"
        |> ignore
    document.AppendLine $"fragment F%i{length} on Query {{ a }}"
    |> ignore
    document.ToString ()

[<Fact>]
let ``Document size counts all the fragments for every operation that reaches a cycle`` () =
    let document =
        "query A { ...X } query B { ...C } query D { a } \
         fragment X on Query { a ...C } fragment C on Query { b ...C } fragment Y on Query { c d e }"
    let struct (selections, _) = measureDocument Int64.MaxValue (Parser.parse document)
    // The fragments have two, two and three selections, seven in all. A spreads the two of X, and reaches the cycle through
    // it, so it counts the seven as well; B spreads the cycle itself, and D has one selection
    selections |> equals (int64 ((1 + 2 + 7) + (1 + 7) + 1 + 7))

[<Theory>]
[<InlineData("subscription { ...C }", "a")>]
[<InlineData("query($v: Int) { ...C }", "list(x: [$v])")>]
let ``Many operations spreading a cycle of many selections are rejected`` (operation : string) (field : string) =
    // The spreads of a cycle are not inlined, yet some rules follow them for every operation
    let operations = String.Join (" ", Seq.replicate 12_000 operation)
    let spreads = String.Join (" ", Seq.replicate 12_000 "...C")
    let document = Parser.parse $"%s{operations} fragment C on Query {{ %s{field} %s{spreads} }}"
    runIsolated (fun () -> validateDocument introspectionSchema document |> errorMessages)
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

let private apolloQuery =
    """query {
  user {
    id
    name
    ...UserDetails
  }
}

fragment UserDetails on User {
  email
  age
  ...MoreDetails
}

fragment MoreDetails on User {
  address
  phone
}"""

let private apolloBiggerQuery =
    """query {
  user {
    email
    age
    address
    phone
    ...UserDetails
  }
}

fragment UserDetails on User {
  id
  name
  email
  age
  ...MoreDetails
}

fragment MoreDetails on User {
  id
  name
  address
  phone
}"""

[<Fact>]
let ``Document size counts every definition with its fragment spreads inlined`` () =
    // Apollo Server counts 9 and 15 selections for the operations alone; the fragment definitions add 5 + 2 and 9 + 4
    let struct (querySelections, _) = measureDocument Int64.MaxValue (Parser.parse apolloQuery)
    let struct (biggerQuerySelections, _) = measureDocument Int64.MaxValue (Parser.parse apolloBiggerQuery)
    querySelections |> equals 16L
    biggerQuerySelections |> equals 28L

[<Fact>]
let ``Selection limit accepts a document at the limit and rejects a bigger one`` () =
    let validateWithLimit =
        Parser.parse
        >> validateDocumentWithLimits 16 128 100 introspectionSchema
    validateWithLimit apolloQuery |> equals Success
    validateWithLimit apolloBiggerQuery
    |> errorMessages
    |> equals [| tooManySelections 16 |]

[<Fact>]
let ``Fragment bomb is rejected quickly`` () =
    let errors =
        runIsolated (fun () ->
            validate (fragmentBomb "query Q { ...F0 }" 20)
            |> errorMessages
        )
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Unused fragment bomb is rejected quickly`` () =
    let errors = runIsolated (fun () -> validate (fragmentBomb "{ a }" 20) |> errorMessages)
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Many operations spreading a large fragment are rejected`` () =
    let operations = 200
    let fields = 1000
    // An operation takes about 25 characters, and an aliased field about 10
    let document = StringBuilder (operations * 25 + fields * 10)
    for i in 0 .. operations - 1 do
        document.AppendLine $"query Q%i{i} {{ ...Big }}" |> ignore
    document.Append "fragment Big on Query {" |> ignore
    for i in 0 .. fields - 1 do
        document.Append $" a%i{i}: a" |> ignore
    document.AppendLine " }" |> ignore
    let errors = runIsolated (fun () -> validate (document.ToString ()) |> errorMessages)
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Fragment traversal bomb is rejected quickly`` () =
    // Hot Chocolate: Fragment_Traversal_Bomb_Should_Complete_Quickly (CVE-2025-32032).
    // Hot Chocolate accepts this document; it inlines 50^9 selections here, so the selection limit rejects it.
    let names = "ABCDEFGHIJ"
    let spreadsPerFragment = 50
    // A spread takes 5 characters, and the rest of a fragment about 30
    let document = StringBuilder (names.Length * (spreadsPerFragment * 5 + 30))
    document.AppendLine "{...A}" |> ignore
    for i in 0 .. names.Length - 2 do
        let spreads = String.replicate spreadsPerFragment $" ...%c{names[i + 1]}"
        document.AppendLine $"fragment %c{names[i]} on Query {{%s{spreads} }}"
        |> ignore
    document.AppendLine $"fragment %c{names[names.Length - 1]} on Query {{ __typename }}"
    |> ignore
    let errors = runIsolated (fun () -> validate (document.ToString ()) |> errorMessages)
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Fragment expansion bomb is rejected quickly`` () =
    // Hot Chocolate: Fragment_Expansion_Bomb_Should_Complete_Quickly (CVE-2025-32032).
    // Hot Chocolate accepts this document; it inlines 2^20 field selections here, so the selection limit rejects it.
    let depth = 20
    // A fragment takes about 80 characters
    let document = StringBuilder ((depth + 1) * 80)
    document.AppendLine "{ field { ...F0 } }" |> ignore
    for i in 0 .. depth - 1 do
        document.AppendLine $"fragment F%i{i} on Query {{ fa: field {{ ...F%i{i + 1} }} fb: field {{ ...F%i{i + 1} }} }}"
        |> ignore
    document.AppendLine $"fragment F%i{depth} on Query {{ __typename }}"
    |> ignore
    let errors = runIsolated (fun () -> validate (document.ToString ()) |> errorMessages)
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Deep fragment expansion is valid`` () =
    // Hot Chocolate: Deep_Fragment_Expansion
    let depth = 10
    // A fragment takes about 80 characters
    let document = StringBuilder ((depth + 1) * 80)
    document.AppendLine "query { me { ...F0 } }" |> ignore
    for i in 0 .. depth - 1 do
        document.AppendLine $"fragment F%i{i} on User {{ a: friend {{ ...F%i{i + 1} }} b: friend {{ ...F%i{i + 1} }} }}"
        |> ignore
    document.AppendLine $"fragment F%i{depth} on User {{ a: id b: id }}"
    |> ignore
    let actual = runIsolated (fun () -> validate (document.ToString ()))
    actual |> equals Success

[<Fact>]
let ``Inline fragments with many aliased typename fields validate quickly`` () =
    // Hot Chocolate: Inline_Fragment_TypeName_Amplification_Should_Be_Rejected_By_Parser (CVE-2023-26144)
    let fragments = 10
    let fields = 500
    // An aliased field takes about 18 characters, and the rest of an inline fragment about 24
    let document = StringBuilder (fragments * (fields * 18 + 24))
    document.AppendLine "{" |> ignore
    for _ in 1..fragments do
        document.Append "  ... on Query {" |> ignore
        for j in 0 .. fields - 1 do
            document.Append $" f%i{j}: __typename" |> ignore
        document.AppendLine " }" |> ignore
    document.AppendLine "}" |> ignore
    let actual = runIsolated (fun () -> validate (document.ToString ()))
    actual |> equals Success

[<Fact>]
let ``Long fragment chain is rejected without overflowing the stack`` () =
    let errors = runIsolated (fun () -> validate (fragmentChain "{ ...F0 }" 10_000) |> errorMessages)
    errors
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Fragment chain deeper than the nesting limit is rejected`` () =
    let errors = runIsolated (fun () -> validate (fragmentChain "{ ...F0 }" 200) |> errorMessages)
    errors
    |> equals [| nestedTooDeeply DocumentLimitsDefaults.MaxNestingDepth |]

[<Fact>]
let ``Document size counts the directives of selections and their arguments`` () =
    let document =
        "{ a @include(if: true) @skip(if: false) ... @include(if: true) { b } ...F @include(if: true) } \
         fragment F on Query { c @include(if: true) }"
    let struct (selections, _) = measureDocument Int64.MaxValue (Parser.parse document)
    // The operation: a with two directives, the inline fragment with one and its b, the spread with one and the c with one
    // that it inlines, each directive with an argument. The fragment definition: c with one directive and its argument
    selections |> equals 18L

let nestingDepths : TheoryData<string, int> =
    TheoryData<string, int> [|
        // The selection set of the field adds a level, and the list in it three more
        struct ("{ field { list(x: [[[1]]]) } }", 5)
        struct ("{ list(x: { a: [{ b: [] }] }) }", 5)
        struct ("{ a @include(if: [[true]]) }", 3)
        struct ("{ ... @include(if: [[true]]) { a } }", 3)
        // The spread adds a level to those of the argument in the fragment
        struct ("{ ...F } fragment F on Query { list(x: [[1]]) }", 4)
        struct ("query @include(if: [[[true]]]) { a }", 3)
        struct ("fragment F on Query @include(if: [[[true]]]) { a }", 3)
        // The arguments of the directives of a fragment are read wherever it is spread, below the level of the spread, which
        // is the second one here
        struct ("{ field { ...F } } fragment F on Query @include(if: [[[true]]]) { a }", 5)
        struct ("query($a: Int = [[[1]]]) { a }", 3)
        // Two lists, each of them and their items not null
        struct ("query($a: [[Int!]!]!) { a }", 5)
    |]

[<Theory>]
[<MemberData(nameof nestingDepths)>]
let ``Document nesting counts everything that nests`` (document : string) (expected : int) =
    let struct (_, depth) = measureDocument Int64.MaxValue (Parser.parse document)
    depth |> equals expected

[<Fact>]
let ``Directive arguments of a fragment are nested below every spread of it`` () =
    // This list is within the limit where the fragment is defined, but validation reads it again below each spread, which is
    // at the second level here
    let list = String.replicate 127 "[" + "true" + String.replicate 127 "]"
    let errors =
        runIsolated (fun () ->
            validate $"{{ field {{ ...F }} }} fragment F on Query @include(if: %s{list}) {{ a }}"
            |> errorMessages
        )
    errors
    |> equals [| nestedTooDeeply DocumentLimitsDefaults.MaxNestingDepth |]

[<Fact>]
let ``Directives of a fragment spread many times are rejected`` () =
    // Validation reports duplicate directives once, yet expands those of a fragment once for each spread of it
    let directives = String.replicate 1_000 " @defer"
    let spreads = String.Join (" ", Seq.replicate 5_000 "...F")
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ ... on Query%s{directives} {{ a }} }}"
    runIsolated (fun () -> validateDocument introspectionSchema document |> errorMessages)
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Theory>]
[<InlineData "a @nope(%s)">]
[<InlineData "... @defer(%s) { a }">]
let ``Directive arguments of a fragment spread many times are rejected`` (selection : string) =
    let arguments = String.Join (" ", Seq.init 10_000 (fun i -> $"a%i{i}: 1"))
    let spreads = String.Join (" ", Seq.replicate 1_000 "...F")
    let selection = selection.Replace ("%s", arguments, StringComparison.Ordinal)
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ %s{selection} }}"
    runIsolated (fun () -> validateDocument introspectionSchema document |> errorMessages)
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Executor rejects a document with two hundred thousand fields`` () =
    let query = "{ " + String.Join (" ", Seq.replicate 200_000 "a") + " }"
    let executor = Executor (schema)
    let result = runIsolated (fun () -> executor.CreateExecutionPlan query)
    match result with
    | Ok _ -> fail "Expected the execution plan to be rejected."
    | Error (struct (_, errors)) ->
        [| for error in errors -> error.Message |]
        |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Document size saturates at the cap instead of overflowing`` () =
    // Seventy fragments that each spread the next one twice inline more selections than a 64-bit integer holds
    let document = Parser.parse (fragmentBomb "{ ...F0 }" 70)
    let struct (selections, _) = measureDocument Int64.MaxValue document
    selections |> equals Int64.MaxValue

/// <summary>
/// A query whose field of each of the levels selects the field of the level below it twice, which makes two to the power of the
/// levels of selections.
/// </summary>
/// <remarks>
/// The parser creates a node for each occurrence in the text, so only a document that is built in code can share the nodes.
/// </remarks>
let private sharedFieldDocument (levels : int) =
    let field name selectionSet =
        Field {
            Name = name
            Alias = ValueNone
            Arguments = []
            Directives = []
            SelectionSet = selectionSet
        }
    let mutable level = field "a" []
    for _ in 1..levels do
        level <- field "field" [ level; level ]
    {
        Definitions = [
            OperationDefinition {
                OperationType = Query
                Name = ValueNone
                VariableDefinitions = []
                Directives = []
                SelectionSet = [ level ]
            }
        ]
    }

[<Fact>]
let ``Document that selects shared fields many times is rejected quickly`` () =
    // Visiting the selections once for each path to them takes two billion steps, yet the first 25,001 of them are enough
    runIsolated (fun () ->
        validateDocument introspectionSchema (sharedFieldDocument 30)
        |> errorMessages
    )
    |> equals [| tooManySelections DocumentLimitsDefaults.MaxRecursiveSelections |]

[<Fact>]
let ``Deeply nested default values are rejected without overflowing the stack`` () =
    let mutable value = IntValue 1L
    for _ in 1..100_000 do
        value <- ListValue [ value ]
    let document =
        match (Parser.parse "query($a: Int) { hello }").Definitions with
        | [ OperationDefinition operation ] ->
            let variables = [ for variable in operation.VariableDefinitions -> { variable with DefaultValue = Some value } ]
            { Definitions = [ OperationDefinition { operation with VariableDefinitions = variables } ] }
        | _ -> failwith "Unexpected document"
    runIsolated (fun () -> validateDocument introspectionSchema document |> errorMessages)
    |> equals [| nestedTooDeeply DocumentLimitsDefaults.MaxNestingDepth |]
