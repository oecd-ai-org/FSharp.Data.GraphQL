/// The limit of the errors that validation reports, and of those that it builds
module FSharp.Data.GraphQL.Tests.ValidationDoSTests.ErrorLimitTests

open System
open Xunit

open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Validation
open FSharp.Data.GraphQL.Validation.Ast

[<Fact>]
let ``Validation errors are capped`` () =
    let fields = String.Join (" ", Seq.init 500 (fun i -> $"zz%i{i}"))
    let errors = validate $"{{ %s{fields} }}" |> errorMessages
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors
    |> Array.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."

[<Fact>]
let ``Collecting validation errors stops once the limit is exceeded`` () =
    let called = ref 0
    use _ = ErrorLimit.within 3
    let result =
        seq { 1..1_000 }
        |> ValidationResult.collect (fun i ->
            called.Value <- called.Value + 1
            AstError.AsResult $"error %i{i}"
        )
    result
    |> errorMessages
    |> equals [| "error 1"; "error 2"; "error 3"; "error 4" |]
    // One error beyond the limit is enough to know that validation reports too many
    called.Value |> equals 4

[<Fact>]
let ``Collecting stops in the nested collections too once one has found more errors than the limit`` () =
    let childrenCalled = ref 0
    use _ = ErrorLimit.within 3
    let result =
        seq { 1..10 }
        |> ValidationResult.collect (fun parent ->
            // The errors of a selection followed by the validation of its children, as the rules over all the selections do
            let own =
                seq { 1..4 }
                |> ValidationResult.collect (fun i -> AstError.AsResult $"parent %i{parent}, error %i{i}")
            let children =
                seq { 1..1_000 }
                |> ValidationResult.collect (fun _ ->
                    childrenCalled.Value <- childrenCalled.Value + 1
                    Success
                )
            ValidationResult.(@@) own children
        )
    result
    |> errorMessages
    |> equals [| for i in 1..4 -> $"parent 1, error %i{i}" |]
    // The first parent has more errors than the limit of its own, so neither its children nor the other parents are visited
    childrenCalled.Value |> equals 0

[<Fact>]
let ``Exhausting the error limit ends with its scope`` () =
    let exhaust () =
        use _ = ErrorLimit.within 1
        seq { 1..5 }
        |> ValidationResult.collect (fun i -> AstError.AsResult $"error %i{i}")
        |> ignore
        (ErrorLimit.scope ()).IsExhausted |> equals true
    use _ = ErrorLimit.within 3
    (ErrorLimit.scope ()).IsExhausted |> equals false
    exhaust ()
    (ErrorLimit.scope ()).IsExhausted |> equals false
    ErrorLimit.current () |> equals 3

[<Fact>]
let ``Error limit is restored when its scope ends`` () =
    let inner () =
        use _ = ErrorLimit.within 7
        ErrorLimit.current () |> equals 7
    let outer () =
        use _ = ErrorLimit.within 3
        inner ()
        ErrorLimit.current () |> equals 3
    ErrorLimit.current () |> equals Int32.MaxValue
    outer ()
    ErrorLimit.current () |> equals Int32.MaxValue

[<Fact>]
let ``Validation of many unknown arguments selected by many fragment spreads does not build all their errors`` () =
    // The two million errors of this document take seconds and gigabytes to build, for the hundred that are reported
    let arguments = String.Join (", ", Seq.init 1_000 (fun i -> $"x%i{i}: 1"))
    let spreads = String.Join (" ", Seq.replicate 2_000 "...F")
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ a(%s{arguments}) }}"
    let struct (errors, allocated) =
        runIsolated (fun () ->
            allocatedBy (fun () ->
                validateDocument introspectionSchema document
                |> errorMessages
            )
        )
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors
    |> Array.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Validation of duplicate arguments selected by many fragment spreads stays within the error limit`` () =
    let arguments = String.Join (", ", Seq.replicate 5_000 "x: [1]")
    let spreads = String.Join (" ", Seq.replicate 1_000 "...F")
    let document = Parser.parse $"{{ %s{spreads} }} fragment F on Query {{ list(%s{arguments}) }}"
    let struct (errors, allocated) =
        runIsolated (fun () ->
            allocatedBy (fun () ->
                validateDocument introspectionSchema document
                |> errorMessages
            )
        )
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    Assert.InRange (allocated, 0L, allocationBudget)

[<Fact>]
let ``Validation reporting fifty thousand errors completes quickly`` () =
    let fields = String.Join (" ", Seq.init 50_000 (fun i -> $"zz%i{i}"))
    let document = Parser.parse $"{{ %s{fields} }}"
    let errors =
        runIsolated (fun () ->
            validateDocumentWithLimits Int32.MaxValue 128 Int32.MaxValue introspectionSchema document
            |> errorMessages
        )
    errors |> Array.length |> equals 50_000

[<Fact>]
let ``Validation of a field with too many errors does not validate its many children`` () =
    // The field has more unknown arguments than are reported. Its spreads select a field with many arguments that are all
    // known, which takes about half a minute to check for errors that are not reported anyway
    let unknownArguments =
        String.Join (", ", Seq.init (DocumentLimitsDefaults.MaxValidationErrors + 1) (fun i -> $"u%i{i}: 1"))
    let knownArguments = String.Join (", ", Seq.replicate 60_000 "x: 1")
    let spreads = String.Join (" ", Seq.replicate 10_000 "...F")
    let document =
        Parser.parse
            $"{{ field(%s{unknownArguments}) {{ %s{spreads} }} }} fragment F on Query {{ list(%s{knownArguments}) }}"
    let errors = runIsolated (fun () -> validateDocument introspectionSchema document |> errorMessages)
    errors
    |> Array.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors
    |> Array.head
    |> equals "Field 'field' of type 'Query' does not have an input named 'u0' in its definition."
    errors
    |> Array.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."
