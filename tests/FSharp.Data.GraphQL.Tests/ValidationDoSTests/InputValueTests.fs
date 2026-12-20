/// The literals and the variables of arguments, and the default values of variables
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.InputValueTests

open System
open System.Text
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Types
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
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)

let private canNotCoerce name =
    $"Argument field or value named '%s{name}' can not be coerced. It does not match a valid literal representation for the type."

[<Fact>]
let ``Validation checks the field of a fragment against the variables of each operation spreading it`` () =
    validate """query A($v: Int) { ...F } query B($v: Int = "text") { ...F } fragment F on Query { list(x: [$v]) }"""
    |> errorMessages
    |> equals [ canNotCoerce "x" ]

[<Fact>]
let ``Validation of a list argument selected by many operations checks its literals once`` () =
    // Checking the items again in each of the operations goes through two and a half million items
    let items = String.Join (", ", Seq.replicate 1_000 """{ name: "x" }""")
    let operations = String.Join (" ", Seq.init 2_500 (fun i -> $"query Q%i{i} {{ ...F }}"))
    let document = Parser.parse $"%s{operations} fragment F on Query {{ items(x: [%s{items}]) }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateDocument introspectionSchema document))
    result |> equals Success
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)

[<Theory>]
[<InlineData("query($a: Int = $a) { list(x: [$a]) }", "a")>]
[<InlineData("query($a: Int = $b, $b: Int = $a) { list(x: [$a, $b]) }", "a,b")>]
let ``Validation of a variable default that refers to a variable terminates`` (document : string) (variableNames : string) =
    runIsolated (fun () -> validate document |> errorMessages)
    |> equals [
        for name in variableNames.Split ',' -> $"The default value of variable '$%s{name}' uses a variable. Default values must be constants."
    ]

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
        String.Join (" ", Seq.init 2_500 (fun i -> $"query Q%i{i}($v: Item = {{ name: 1 }}) {{ ...F }}"))
    let context = getContext $"%s{operations} fragment F on Query {{ items(x: [%s{items}, $v]) }}"
    let struct (result, allocated) =
        runIsolated (fun () -> allocatedBy (fun () -> validateInputValues context))
    result |> errorMessages |> List.length |> equals 2_500
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)

[<Fact>]
let ``Invalid defaults of variables are searched once for a field that many spreads select`` () =
    // The smaller of the two sets is searched, and both are large: the variables with an invalid default and those used
    let definitions = String.Join (", ", Seq.init 20_000 (fun i -> $"$w%i{i}: Int = \"x\""))
    let values = String.Join (", ", Seq.init 20_000 (fun i -> $"$v%i{i}"))
    let spreads = String.Join (" ", Seq.replicate 24_000 "...F")
    let context = getContext $"query(%s{definitions}) {{ %s{spreads} }} fragment F on Query {{ list(x: [%s{values}]) }}"
    runIsolated (fun () -> validateInputValues context)
    |> equals Success

[<Fact>]
let ``Input value rule checks the values of a fragment once for all the operations spreading it`` () =
    let items = String.Join (", ", Seq.init 4_000 string)
    let document = StringBuilder ()
    for i in 0..11_999 do
        document.AppendLine $"query Q%i{i}($v: Int) {{ ...B }}"
        |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{items}], v: $v) }}"
    |> ignore
    let ast = Parser.parse (document.ToString ())
    let actual = runIsolated (fun () -> validateDocument introspectionSchema ast)
    actual |> equals Success

[<Fact>]
let ``Input value rule checks the default value of each variable used in a value once`` () =
    // Searching the variable definitions for every use of a variable is quadratic in the number of variables
    let definitions = String.Join (" ", Seq.init 40_000 (fun i -> $"$v%i{i}: Int = 1"))
    let usages = String.Join (", ", Seq.init 40_000 (fun i -> $"$v%i{i}"))
    let ast = Parser.parse $"query Q(%s{definitions}) {{ values(list: [%s{usages}]) }}"
    let actual = runIsolated (fun () -> validateDocument introspectionSchema ast)
    actual |> equals Success

[<Fact>]
let ``Input value rule checks a variable used many times in a value once for each operation`` () =
    // A variable is listed once however often a value uses it: listing every use makes each operation that spreads the
    // fragment check the same default value once for every use
    let usages = String.Join (", ", Seq.replicate 2_000 "$v")
    let document = StringBuilder ()
    for i in 0..1_999 do
        document.AppendLine $"query Q%i{i}($v: Int = 1) {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (actual, allocated) = runIsolated (fun () -> allocatedBy (fun () -> validateInputValues context))
    actual |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Input value rule checks a variable that many arguments use once for each operation`` () =
    // Going through the arguments again takes gigabytes, both for the operations that define the variable without a default
    // value and for those that define it with a right one
    let arguments = String.Join (", ", Seq.replicate 4_000 "v: $v")
    let document = StringBuilder ()
    for i in 0..1_999 do
        document.AppendLine $"query Q%i{i}($v: Int) {{ ...B }} query R%i{i}($v: Int = 1) {{ ...B }}"
        |> ignore
    document.AppendLine $"fragment B on Query {{ values(%s{arguments}) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (actual, allocated) = runIsolated (fun () -> allocatedBy (fun () -> validateInputValues context))
    actual |> equals Success
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Input value rule checks only the variables an operation defines against the variables of a value`` () =
    // Every operation defines one variable, and the fragment it spreads uses a hundred and fifty thousand: looking each of
    // them up among the variables of the operation takes time proportional to their number for every operation
    let usages = String.Join (", ", Seq.init 150_000 (fun i -> $"$v%i{i}"))
    let document = StringBuilder ()
    for i in 0..9_999 do
        document.AppendLine $"query Q%i{i}($v0: Int = 1) {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let actual = runIsolated (fun () -> validateInputValues context)
    actual |> equals Success

[<Fact>]
let ``Input value rule looks the fields of an input object up by name`` () =
    // The object gives every field of its type, so searching all the fields of the type for each of them takes time
    // quadratic in their number
    let count = 80_000
    let inputType =
        Define.InputObject<obj> ("Big", [ for i in 0 .. count - 1 -> Define.Input ($"f%i{i}", Nullable IntType) ])
    let queryType =
        Define.Object<obj>("Query", [ Define.Field ("one", StringType, [ Define.Input ("arg", inputType) ], (fun _ _ -> "")) ])
    let fields = String.Join (", ", Seq.init count (fun i -> $"f%i{i}: 1"))
    let context = getContextIn (Schema queryType) $"{{ one(arg: {{ %s{fields} }}) }}"
    let actual = runIsolated (fun () -> validateInputValues context)
    actual |> equals Success

[<Fact>]
let ``Input value rule stops after the error limit`` () =
    // Every operation spreading the fragment would report each invalid value of it again, and the invalid values of a
    // list are the errors of one argument
    let strings = String.Join (", ", Seq.init 2_000 (fun i -> $"\"s%i{i}\""))
    let document = StringBuilder ()
    for i in 0..1_999 do
        document.AppendLine $"query Q%i{i} {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{strings}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let errors =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            validateInputValues context |> errorMessages
        )
    // The fragment is checked first, and the invalid values of it are cut off at the limit, so no operation spreading it
    // is checked
    errors
    |> List.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)

[<Fact>]
let ``Input value rule stops after the error limit in a value using an invalid default value many times`` () =
    // Every use of the variable in the list is an error of its own
    let usages = String.Join (", ", Seq.replicate 2_000 "$v")
    let context = getContext $"query Q($v: Int = \"s\") {{ values(list: [%s{usages}]) }}"
    let errors =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            validateInputValues context |> errorMessages
        )
    errors
    |> List.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)

/// The input object that the lists of the queries of the tests below are made of: walking a value of it takes memory, so
/// that walking a list of them again and again is told from walking it once by the memory it takes
let private itemType =
    Define.InputObject<obj> ("Item", [ for name in [ "a"; "b"; "c"; "d"; "e" ] -> Define.Input (name, Nullable IntType) ])

/// A query with a field that takes a list of items, and a field that takes a hundred and fifty of them
let private itemSchema =
    let items (name : string) = Define.Input (name, Nullable (ListOf (Nullable itemType)))
    Schema (
        Define.Object<obj>(
            "Query",
            [
                Define.Field ("one", StringType, [ items "items" ], (fun _ _ -> ""))
                Define.Field ("many", StringType, [ for i in 0..149 -> items $"items%i{i}" ], (fun _ _ -> ""))
            ]
        )
    )

/// The text of the given number of valid items of a list
let private validItems (count : int) = String.Join (", ", Seq.replicate count "{ a: 1, b: 2, c: 3, d: 4, e: 5 }")

let private nullForNonNull (name : string) =
    $"Argument '%s{name}' value can not be coerced. It's type is non-nullable but the argument has a null value."

let private missingField (name : string) (typeName : string) (field : string) =
    $"Can not coerce argument '%s{name}'. Argument definition '%s{typeName}' have a required field '%s{field}', but that field does not exist in the literal value for the argument."

let private unknownField (name : string) (field : string) =
    $"Can not coerce argument '%s{name}'. The field '%s{field}' is not a valid field in the argument definition."

[<Fact>]
let ``Input value rule finds what is wrong with a value of a fragment once for all the operations spreading it`` () =
    // Each operation spreading the fragment reports the invalid item at the end of the list again, up to the error limit,
    // and finding it takes walking all the valid items before it
    let document = StringBuilder ()
    for i in 0..299 do
        document.AppendLine $"query Q%i{i} {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ one(items: [%s{validItems 3_000}, \"s\"]) }}"
    |> ignore
    let context = getContextIn itemSchema (document.ToString ())
    let struct (result, allocated) =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            allocatedBy (fun () -> validateInputValues context)
        )
    let errors = errorsOf result
    errors
    |> List.map _.Message
    |> equals (List.replicate (DocumentLimitsDefaults.MaxValidationErrors + 1) (canNotCoerce "items"))
    // Each is reported at the selection that uses the value: the fragment first, then the operations in order
    errors
    |> Seq.take 3
    |> Seq.map errorPath
    |> Seq.toList
    |> equals [ [ "B"; "one" ]; [ "Q0"; "one" ]; [ "Q1"; "one" ] ]
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Input value rule finds what is wrong with a default value once however many arguments use it`` () =
    // The errors of the default value name the argument that uses the variable, but what is wrong with the value does not
    // depend on the argument: walking it again for each argument, up to the error limit, takes time and memory for each
    let uses = String.Join (", ", Seq.init 150 (fun i -> $"items%i{i}: $v"))
    let context = getContextIn itemSchema $"query Q($v: [Item] = [%s{validItems 3_000}, \"s\"]) {{ many(%s{uses}) }}"
    let struct (result, allocated) =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            allocatedBy (fun () -> validateInputValues context)
        )
    result
    |> errorsOf
    |> List.map _.Message
    |> equals [ for i in 0 .. DocumentLimitsDefaults.MaxValidationErrors -> canNotCoerce $"items%i{i}" ]
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Input value rule does not go through the variables of an invalid value for every operation reporting it`` () =
    // The fragment uses a hundred thousand variables and one invalid item, and each operation defines only the first
    // variable: reporting the invalid item for each of them must not go through all the variables again
    let usages = String.Join (", ", Seq.init 100_000 (fun i -> $"$v%i{i}"))
    let document = StringBuilder ()
    for i in 0..299 do
        document.AppendLine $"query Q%i{i}($v0: Int = 1) {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [\"s\", %s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (result, allocated) =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            allocatedBy (fun () -> validateInputValues context)
        )
    result
    |> errorsOf
    |> List.map _.Message
    |> equals (List.replicate (DocumentLimitsDefaults.MaxValidationErrors + 1) (canNotCoerce "list"))
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Input value rule does not go through the variables of a value for every operation defining one with an invalid default value`` () =
    // The value is right, and each operation defines the first of the hundred thousand variables that it uses with a default
    // value that is not: the use of that variable is found without going through the others for each of the operations
    let usages = String.Join (", ", Seq.init 100_000 (fun i -> $"$v%i{i}"))
    let document = StringBuilder ()
    for i in 0..299 do
        document.AppendLine $"query Q%i{i}($v0: Int = \"s\") {{ ...B }}" |> ignore
    document.AppendLine $"fragment B on Query {{ values(list: [%s{usages}]) }}"
    |> ignore
    let context = getContext (document.ToString ())
    let struct (result, allocated) =
        runIsolated (fun () ->
            use _ = ErrorLimit.within DocumentLimitsDefaults.MaxValidationErrors
            allocatedBy (fun () -> validateInputValues context)
        )
    let errors = errorsOf result
    errors
    |> List.map _.Message
    |> equals (List.replicate (DocumentLimitsDefaults.MaxValidationErrors + 1) (canNotCoerce "list"))
    // The fragment has no variables, so only the operations report the default value, each in order
    errors
    |> Seq.take 2
    |> Seq.map errorPath
    |> Seq.toList
    |> equals [ [ "Q0"; "values" ]; [ "Q1"; "values" ] ]
    Assert.InRange (allocated, 0L, allocationBudget)

/// A query with a field whose arguments are an input object with required and optional fields, a list of them, and a
/// number that must be given
let private shapeSchema =
    let point =
        Define.InputObject<obj> (
            "Point",
            [
                Define.Input ("x", IntType)
                Define.Input ("y", IntType)
                Define.Input ("label", Nullable StringType)
            ]
        )
    Schema (
        Define.Object<obj>(
            "Query",
            [
                Define.Field (
                    "shape",
                    StringType,
                    [
                        Define.Input ("point", Nullable point)
                        Define.Input ("points", Nullable (ListOf point))
                        Define.Input ("id", IntType)
                    ],
                    (fun _ _ -> "")
                )
            ]
        )
    )

/// The fragment is wrong in every way a value can be, and uses variables whose default values are wrong in the operations
/// in other ways
let private wrongValueDocument =
    """fragment F on Query {
  shape(point: { x: $x, label: 1, extra: 2 }, points: [{ x: 1, y: $y }, $p, null, "s", $p], id: null)
}
query Q1($x: Int = "bad", $y: Int = 1.5, $p: Point = { x: "no" }) { ...F }
query Q2($x: Int = 1, $p: Point = { x: 1, y: 2 }) { ...F }
query Q3 { ...F }
query Q4($x: Nope = 1, $y: Int = 1) { ...F }"""

[<Fact>]
let ``Input value rule reports every error of a value in order for each operation spreading it`` () =
    // The errors of each use are reported at the path of the operation that spreads the fragment, in the order of the
    // value, and the errors of a default value are reported where the variable is used
    let context = getContextIn shapeSchema wrongValueDocument
    // What is wrong with the value, apart from the variables in it
    let wrongValue = [|
        missingField "point" "Point" "y"
        unknownField "point" "extra"
        canNotCoerce "label"
    |]
    let wrongItems = [| nullForNonNull "points"; canNotCoerce "points"; nullForNonNull "id" |]
    let reportedIn (definition : string) (messages : string seq) =
        messages
        |> Seq.map (fun message -> struct ($"%s{definition}>shape", message))
    let expected = [
        // The fragment is checked without the variables of an operation
        yield! wrongValue |> reportedIn "F"
        yield! wrongItems |> reportedIn "F"
        // The default values of all the variables are wrong: the first is used in an input object, the second in an item
        // of a list, and the third twice in the list, where it is an input object whose default value lacks a field
        yield! wrongValue |> reportedIn "Q1"
        yield!
            [|
                canNotCoerce "x"
                canNotCoerce "y"
                missingField "points" "Point" "y"
                canNotCoerce "x"
                nullForNonNull "points"
                canNotCoerce "points"
                missingField "points" "Point" "y"
                canNotCoerce "x"
                nullForNonNull "id"
            |]
            |> reportedIn "Q1"
        // The default values of the variables defined are right
        yield! wrongValue |> reportedIn "Q2"
        yield! wrongItems |> reportedIn "Q2"
        // There are no variables
        yield! wrongValue |> reportedIn "Q3"
        yield! wrongItems |> reportedIn "Q3"
        // The type of a variable that is not an input type, which no default value can match
        yield! wrongValue |> reportedIn "Q4"
        yield!
            [| canNotCoerce "x"; nullForNonNull "points"; canNotCoerce "points"; nullForNonNull "id" |]
            |> reportedIn "Q4"
    ]
    let errors = runIsolated (fun () -> validateInputValues context |> errorsOf)
    errors
    |> List.map (fun error -> struct (String.Join (">", errorPath error), error.Message))
    |> equals expected

[<Fact>]
let ``Input value rule reports the same first errors of a value in order whatever the error limit is`` () =
    // Whichever error the limit stops at, the errors up to it are those that are reported without a limit, which keeps the
    // positions of the uses of the variables and of the errors of the values merged in order
    let context = getContextIn shapeSchema wrongValueDocument
    let reported () =
        validateInputValues context
        |> errorsOf
        |> List.map (fun error -> struct (errorPath error, error.Message))
    let allErrors = runIsolated reported
    Assert.NotEmpty allErrors
    for limit in 0 .. allErrors.Length do
        let limited =
            runIsolated (fun () ->
                use _ = ErrorLimit.within limit
                reported ()
            )
        // One error beyond the limit is enough to know that validation reports too many
        equals (struct (limit, List.truncate (limit + 1) allErrors)) (struct (limit, limited))

/// The errors, up to the error limit, of a query whose variable $p has a default value with three errors, each of which
/// every use of the variable reports for the argument that uses it
let private reportedWithDefaultValueErrors (limit : int) (selection : string) =
    let context = getContextIn shapeSchema $"query Q($p: Point = {{ extra: 1 }}) {{ %s{selection} }}"
    runIsolated (fun () ->
        use _ = ErrorLimit.within limit
        validateInputValues context |> errorsOf
    )

[<Fact>]
let ``Input value rule stops at the error limit within the errors of the second use of a default value`` () =
    let limit = 3
    let errors = reportedWithDefaultValueErrors limit "shape(points: [$p, $p], id: 1)"
    // The first use of the variable reports its three errors, and the second one the error beyond the limit, not all three
    errors
    |> List.map _.Message
    |> equals [
        missingField "points" "Point" "x"
        missingField "points" "Point" "y"
        unknownField "points" "extra"
        missingField "points" "Point" "x"
    ]
    errors
    |> List.map errorPath
    |> equals (List.replicate (limit + 1) [ "Q"; "shape" ])

[<Fact>]
let ``Input value rule stops at the error limit within the errors of a use of a default value that follows other errors`` () =
    let limit = 3
    let errors = reportedWithDefaultValueErrors limit "shape(points: [1, 2, $p], id: 1)"
    // The two items that are not input objects are errors, so the use of the variable reports two of its three errors
    errors
    |> List.map _.Message
    |> equals [
        canNotCoerce "points"
        canNotCoerce "points"
        missingField "points" "Point" "x"
        missingField "points" "Point" "y"
    ]
    errors
    |> List.map errorPath
    |> equals (List.replicate (limit + 1) [ "Q"; "shape" ])

[<Fact>]
let ``Variables whose default value uses a variable are reported instead of followed`` () =
    // The input value rule followed the default value of a variable used in an argument, and so a variable used in a
    // default value, forever: both when the default value can be coerced and when it cannot
    let coercible =
        runIsolated (fun () -> validate "query Q($a: Int = $a, $b: [Int] = [1, $a]) { values(v: $a) other: values(list: $b) }")
    coercible
    |> errorMessages
    |> equals [
        "The default value of variable '$a' in operation 'Q' uses a variable. Default values must be constants."
        "The default value of variable '$b' in operation 'Q' uses a variable. Default values must be constants."
    ]
    let invalid = runIsolated (fun () -> validate "query Q($b: [Int] = [\"s\", $b]) { values(list: $b) }")
    invalid
    |> errorMessages
    |> equals [
        "Argument field or value named 'list' can not be coerced. It does not match a valid literal representation for the type."
        "The default value of variable '$b' in operation 'Q' uses a variable. Default values must be constants."
    ]

[<Fact>]
let ``Input value rule finds one error more only after a field that uses up the error limit`` () =
    let limit = DocumentLimitsDefaults.MaxValidationErrors
    let usages = String.Join (", ", Seq.replicate limit "$v")
    let context =
        getContext $"query Q($v: Int = \"s\") {{ a: values(list: [%s{usages}]) b: values(list: [%s{usages}]) }}"
    let errors =
        runIsolated (fun () ->
            use _ = ErrorLimit.within limit
            validateInputValues context |> errorMessages
        )
    errors |> List.length |> equals (limit + 1)

[<Fact>]
let ``Input value rule takes the default value of the first definition of a variable`` () =
    validateInputValues (getContext "query Q($v: Int, $v: Int = \"s\") { values(v: $v) }")
    |> equals Success
