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
    |> List.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors
    |> List.last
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
    |> equals [ "error 1"; "error 2"; "error 3"; "error 4" ]
    // One error beyond the limit is enough to know that validation reports too many
    called.Value |> equals 4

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
    |> List.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    errors
    |> List.last
    |> equals "Too many validation errors, error limit reached. Validation aborted."
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)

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
    |> List.length
    |> equals (DocumentLimitsDefaults.MaxValidationErrors + 1)
    Assert.InRange (allocated, 0L, 64L * 1024L * 1024L)

[<Fact>]
let ``Validation reporting fifty thousand errors completes quickly`` () =
    let fields = String.Join (" ", Seq.init 50_000 (fun i -> $"zz%i{i}"))
    let document = Parser.parse $"{{ %s{fields} }}"
    let errors =
        runIsolated (fun () ->
            validateDocumentWithLimits Int32.MaxValue 128 Int32.MaxValue introspectionSchema document
            |> errorMessages
        )
    errors |> List.length |> equals 50_000
