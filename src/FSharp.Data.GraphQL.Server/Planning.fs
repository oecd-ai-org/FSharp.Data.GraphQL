// The MIT License (MIT)
// Copyright (c) 2016 Bazinga Technologies Inc

module FSharp.Data.GraphQL.Planning

open System
open System.Collections.Generic
open System.Diagnostics
open System.Threading
open FsToolkit.ErrorHandling

open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Extensions
open FSharp.Data.GraphQL.Types
open FSharp.Data.GraphQL.Types.Patterns
open FSharp.Data.GraphQL.Types.Introspection
open FSharp.Data.GraphQL.Introspection

/// Field definition allowing to access the current type schema of this server.
let SchemaMetaFieldDef =
    Define.Field(
        name = "__schema",
        description = "Access the current type schema of this server.",
        typedef = __Schema,
        resolve = fun ctx (_: obj) -> ctx.Schema.Introspected)

/// Field definition allowing to request the type information of a single type.
let TypeMetaFieldDef =
    Define.Field(
        name = "__type",
        description = "Request the type information of a single type.",
        typedef = StructNullable __Type,
        args = [
            { Name = "name"
              Description = ValueNone
              IsSkippable = false
              TypeDef = StringType
              DefaultValue = ValueNone
              ExecuteInput = variableOrElse(InlineConstant >> coerceStringInput >> Result.map box) }
        ],
        resolve = fun ctx (_:obj) ->
            ctx.Schema.Introspected.Types
            |> Seq.vtryFind (fun t -> t.Name = ctx.Arg("name"))
            |> ValueOption.map IntrospectionTypeRef.Named)

/// Field definition allowing to resolve a name of the current Object type at runtime.
let TypeNameMetaFieldDef : FieldDef<obj> =
    Define.Field(
        name = "__typename",
        description = "The name of the current Object type at runtime.",
        typedef = StringType,
        resolve = fun ctx (_:obj) -> ctx.ParentType.Name)

let private tryFindDef (schema: ISchema) (objdef: ObjectDef) (field: Field) : FieldDef option =
        match field.Name with
        | "__schema" when Object.ReferenceEquals(schema.Query, objdef) -> Some (upcast SchemaMetaFieldDef)
        | "__type" when Object.ReferenceEquals(schema.Query, objdef) -> Some (upcast TypeMetaFieldDef)
        | "__typename" -> Some (upcast TypeNameMetaFieldDef)
        | fieldName -> objdef.Fields |> Map.tryFind fieldName

let private objectInfo (ctx: PlanningContext) (parentDef: ObjectDef) field includer =
    match tryFindDef ctx.Schema parentDef field with
    | Some fdef ->
        { Identifier = field.AliasOrName
          Kind = ResolveValue
          ParentDef = parentDef
          ReturnDef =
            match parentDef with
            | SubscriptionObject _ -> (fdef :?> SubscriptionFieldDef).OutputTypeDef
            | Object _ -> fdef.TypeDef
            | _ ->
                Debug.Fail "Must be prevented by validation"
                raise (
                    NotSupportedException
                        $"Object definition '%s{parentDef.Name}' is implemented by '%s{parentDef.GetType().FullName}', which is not supported by query planning"
                )
          Definition = fdef
          Ast = field
          Include = includer
          IsNullable = false }
    | None ->
        Debug.Fail "Must be prevented by validation"
        raise (MalformedGQLQueryException $"No field '%s{field.Name}' was defined in object definition '%s{parentDef.Name}'")

/// The plan of the field selected on a value of an abstract type, for the values of the object type, when that type has the field
let private abstractionInfo (ctx : PlanningContext) (parentDef : OutputDef) (objectDef : ObjectDef) (field : Field) (includer : Includer) =
    tryFindDef ctx.Schema objectDef field
    |> Option.map (fun definition ->
        { Identifier = field.AliasOrName
          ParentDef = parentDef
          ReturnDef = definition.TypeDef
          Definition = definition
          Ast = field
          Kind = ResolveAbstraction Map.empty
          Include = includer
          IsNullable = false }
    )

/// <summary>
/// The includer of a selection that neither has nor inherits a <c>@skip</c> or an <c>@include</c>, always the same instance, so
/// that such a selection is recognized by reference.
/// </summary>
let internal alwaysIncluded : Includer =
    // A lambda on its own would be compiled into a method, and every use of it would make another instance
    let includer : Includer = fun _ -> Ok true
    includer

/// <summary>The includer of a selection that a literal <c>@skip(if: true)</c> or <c>@include(if: false)</c> excludes.</summary>
let private neverIncluded : Includer =
    let includer : Includer = fun _ -> Ok false
    includer

/// <summary>
/// The value of the <c>if</c> argument of a <c>@skip</c> or <c>@include</c> directive given by a variable.
/// </summary>
/// <remarks>
/// The variable can be <see langword="null"/> although the argument cannot: validation allows a nullable variable there when
/// it has a default value, and a request may still pass <see langword="null"/> for it.
/// </remarks>
let private conditionOfVariable (directiveName : string) (variableName : string) : Includer =
    fun variables ->
        match variables.TryGetValue variableName with
        | true, (:? bool as value) -> Ok value
        | _ ->
            let error = {
                CoercionError.InputSource = Unknown
                Message = $"Argument 'if' of directive '@%s{directiveName}' must not be null, but variable '$%s{variableName}' is null."
                ErrorKind = InputCoercion
                Path = []
                FieldErrorDetails = ValueNone
            }
            Error [ error :> IGQLError ]

/// Includes a field that any of the includers includes
let private includeAny (includers : Includer[]) : Includer =
    fun variables ->
        let rec includeFrom index =
            if index = includers.Length then
                Ok false
            else
                match includers[index] variables with
                | Ok false -> includeFrom (index + 1)
                | includedOrError -> includedOrError
        includeFrom 0

let private doesFragmentTypeApply (schema: ISchema) fragment (objectType: ObjectDef) =
    match fragment.TypeCondition with
    | ValueNone -> true
    | ValueSome typeCondition ->
        match schema.TryFindType typeCondition with
        | ValueNone -> false
        | ValueSome conditionalType when conditionalType.Name = objectType.Name -> true
        | ValueSome (Abstract conditionalType) -> schema.IsPossibleType conditionalType objectType
        | _ -> false

/// The arguments of the directive on the field, none when the field does not have it
let private directiveArguments (directiveName : string) (field : Field) =
    field.Directives
    |> List.vtryFind (fun directive -> directive.Name = directiveName)
    |> ValueOption.map _.Arguments

/// <summary>
/// Whether an <c>@defer</c> or <c>@stream</c> directive applies as far as planning can tell: it is disabled only by a
/// literal <c>if: false</c>; an <c>if</c> given through a variable is decided at execution, so the field is planned
/// as deferred.
/// </summary>
let private isEnabledAtPlanning (directive : Directive) =
    match directive.Arguments |> List.vtryFind (fun argument -> argument.Name = "if") with
    | ValueSome { Value = BooleanValue false } -> false
    | _ -> true

let private isDeferredField (field: Field) =
    field.Directives |> List.exists (fun d -> d.Name = "defer" && isEnabledAtPlanning d)

let private isStreamedField (field : Field) =
    field.Directives |> List.exists (fun d -> d.Name = "stream" && isEnabledAtPlanning d)

let private getStreamBufferMode (field : Field) =
    let cast argName value =
        match value with
        | IntValue v -> int v
        | _ ->
            Debug.Fail "Must be prevented by validation"
            raise (
                MalformedGQLQueryException
                    $"Argument '%s{argName}' of the @stream directive on field '%s{field.AliasOrName}' must be an integer, but '%O{value}' was provided"
            )
    let directive =
        field.Directives
        |> List.vtryFind (fun d -> d.Name = "stream")
    let getArg argName (d : Directive) =
        d.Arguments
        |> List.vtryFind (fun x -> x.Name = argName)
        |> ValueOption.map (fun x -> x.Value |> cast argName)
    let interval = getArg "interval"
    let preferredBatchSize = getArg "preferredBatchSize"
    match directive with
    | ValueSome d -> { Interval = interval d; PreferredBatchSize = preferredBatchSize d }
    | ValueNone ->
        // Buffer options are read only for fields that have the @stream directive, so this indicates a planner bug
        Debug.Fail "Must be prevented by validation"
        raise (InvalidOperationException $"Field '%s{field.AliasOrName}' is planned as streamed, but it has no @stream directive")

let private isLiveField (field : Field) =
    field.Directives |> List.exists (fun d -> d.Name = "live")

let private (|Planned|Deferred|Streamed|Live|) field =
    if isStreamedField field then Streamed (getStreamBufferMode field)
    elif isDeferredField field then Deferred
    elif isLiveField field then Live
    else Planned

/// Returns the name of the execution kind for exception messages, without printing the whole planned subtree
let private kindName (kind : ExecutionInfoKind) =
    match kind with
    | ResolveValue -> nameof ResolveValue
    | SelectFields _ -> nameof SelectFields
    | ResolveCollection _ -> nameof ResolveCollection
    | ResolveAbstraction _ -> nameof ResolveAbstraction
    | ResolveDeferred _ -> nameof ResolveDeferred
    | ResolveStreamed _ -> nameof ResolveStreamed
    | ResolveLive _ -> nameof ResolveLive
    | ResolveDeferredFragment _ -> nameof ResolveDeferredFragment

let private getSelectionFrag = function
    | SelectFields(fragmentFields) -> fragmentFields
    | kind ->
        Debug.Fail "Must be prevented by validation"
        raise (InvalidOperationException $"Expected a fragment to be planned as {nameof SelectFields}, but it was planned as {kindName kind}")

let private getAbstractionFrag = function
    | ResolveAbstraction(fragmentFields) -> fragmentFields
    | kind ->
        Debug.Fail "Must be prevented by validation"
        raise (InvalidOperationException $"Expected a fragment to be planned as {nameof ResolveAbstraction}, but it was planned as {kindName kind}")

let private isDeferredFragment (field : ExecutionInfo) =
    match field.Kind with
    | ResolveDeferredFragment _ -> true
    | _ -> false

let private isLive (field : ExecutionInfo) =
    match field.Kind with
    | ResolveLive _ -> true
    | _ -> false

/// The plan of the field without its delivery: a deferred, streamed or live field wraps the plan of the same field delivered with its object
let private withoutDelivery (field : ExecutionInfo) =
    match field.Kind with
    | ResolveDeferred inner
    | ResolveStreamed (inner, _)
    | ResolveLive inner -> inner
    | _ -> field

/// Whether both fields have the directive with the same arguments
let private haveSameDirective (directiveName : string) (field : ExecutionInfo) (other : ExecutionInfo) =
    let arguments = directiveArguments directiveName field.Ast
    arguments.IsSome && arguments = directiveArguments directiveName other.Ast

/// The identifier of the plan entry of a deferred fragment, which no field can have
let private deferredFragmentIdentifier (fragmentId : int) = $"@defer#%i{fragmentId}"

/// How many ids the deferred fragments of the selection set take, those nested in other deferred fragments included
let rec private countFragmentIds (fields : ExecutionInfo list) =
    (0, fields)
    ||> List.fold (fun count field ->
        match field.Kind with
        | ResolveDeferredFragment (_, fragmentId, _, fragmentFields) ->
            count
            |> max (fragmentId + 1)
            |> max (countFragmentIds fragmentFields)
        | _ -> count
    )

/// The selection set with the number added to the id of every deferred fragment, those nested in other deferred fragments included
let rec private shiftFragmentIds (shift : int) (fields : ExecutionInfo list) =
    fields
    |> List.map (fun field ->
        match field.Kind with
        | ResolveDeferredFragment (label, fragmentId, enabled, fragmentFields) ->
            let fragmentId = fragmentId + shift
            { field with
                Identifier = deferredFragmentIdentifier fragmentId
                Kind = ResolveDeferredFragment (label, fragmentId, enabled, shiftFragmentIds shift fragmentFields) }
        | _ -> field
    )

/// Compares lists of execution kinds element by element, by reference
let private kindListComparer =
    { new IEqualityComparer<ExecutionInfoKind list> with
        member _.Equals (x, y) =
            List.length x = List.length y
            && List.forall2 (fun xKind yKind -> obj.ReferenceEquals (xKind, yKind)) x y
        member _.GetHashCode kinds =
            (17, kinds) ||> List.fold (fun hash kind -> (hash * 397) ^^^ LanguagePrimitives.PhysicalHash kind) }

/// <summary>
/// Raised when a plan would hold more fields than a <see cref="PlanBudget"/> allows.
/// </summary>
type internal PlanTooLargeException
    /// <param name="maxFields">The number of fields that the plan may hold.</param>
    (maxFields : int) =
    inherit
        GQLMessageException
            $"The operation is too complex: its plan needs more than %i{maxFields} fields. Select fewer fields on interfaces and unions, or nest fewer type conditions."

/// <summary>
/// The number of fields that may still be put into the selection sets of a plan, shared by everything that builds them.
/// </summary>
/// <remarks>
/// The size of a document does not bound the size of its plan, see <see cref="DocumentLimitsDefaults.MaxPlannedFields"/>.
/// Deferred fragments are merged on several threads while an operation is executed, so the number is changed atomically.
/// </remarks>
[<Sealed>]
type internal PlanBudget
    /// <param name="maxFields">The number of fields that the plan may hold.</param>
    (maxFields : int) =
    let mutable remaining = maxFields

    /// <summary>
    /// Counts one more field, and raises a <see cref="PlanTooLargeException"/> when it is one too many.
    /// </summary>
    member _.TakeField () =
        if Interlocked.Decrement &remaining < 0 then
            raise (PlanTooLargeException maxFields)

/// <summary>
/// Merges the plans of a field selected more than once, the selections under it in selection order, as
/// <c>CollectFields</c> merges the selections of a response name.
/// </summary>
/// <remarks>
/// <para>
/// All the plans of a field are merged at once: merging them one after another would copy the growing selection set
/// of the field for every selection of it, which is quadratic in the number of its selections.
/// </para>
/// <para>
/// A plan shares the plans of the selection sets that are planned the same way, so merging the plans of a field
/// selected twice with fields nested under an abstract type meets the same shared plans once for every possible type at
/// every level. The merged plans are therefore remembered by the plans merged, compared by reference.
/// </para>
/// <para>
/// That does not help with type conditions at several levels: every combination of them selects other plans, so the
/// number of merged plans doubles with every level. The budget bounds them.
/// </para>
/// </remarks>
[<Sealed>]
type internal PlanMerger
    /// <param name="budget">The number of fields that the merged plans may hold.</param>
    (budget : PlanBudget) =
    let mergedKinds = Dictionary<ExecutionInfoKind list, ExecutionInfoKind> (kindListComparer)

    /// The includer of a field selected more than once, which is included when any selection of it is
    let mergeIncluders (first : Includer) (later : Includer seq) : Includer =
        if later |> Seq.forall (fun includer -> obj.ReferenceEquals (includer, first)) then
            first
        else
            let includers = HashSet<Includer> (HashIdentity.Reference)
            includers.Add first |> ignore
            includers.UnionWith later
            if includers.Contains alwaysIncluded then alwaysIncluded else includeAny (Seq.toArray includers)

    /// The number of fields that the merged plans may still hold
    member _.Budget = budget

    /// <summary>
    /// The first field with the plans of every selection of it merged.
    /// </summary>
    /// <remarks>
    /// The field is deferred or streamed only when every selection of it is, with the same arguments. Otherwise one of them
    /// asks for the field with its object, which then holds all of it: the directives let the server deliver sooner than
    /// asked. The field is live when any selection of it is.
    /// </remarks>
    member this.MergeFields (first : ExecutionInfo, later : ExecutionInfo seq) : ExecutionInfo =
        let kinds = [
            (withoutDelivery first).Kind
            for field in later do
                (withoutDelivery field).Kind
        ]
        let kind = this.MergeKinds (first.Identifier, kinds)
        let includer = mergeIncluders first.Include (later |> Seq.map _.Include)
        if obj.ReferenceEquals (kind, first.Kind) && obj.ReferenceEquals (includer, first.Include) && not (later |> Seq.exists isLive) then
            first
        else
            let field = { first with Kind = kind; Include = includer }
            match first.Kind with
            | _ when isLive first || later |> Seq.exists isLive -> { field with Kind = ResolveLive field }
            | ResolveDeferred _ when later |> Seq.forall (haveSameDirective "defer" first) -> { field with Kind = ResolveDeferred field }
            | ResolveStreamed (_, mode) when later |> Seq.forall (haveSameDirective "stream" first) -> { field with Kind = ResolveStreamed (field, mode) }
            | _ -> field

    /// The plans of the selections of a field merged into one
    member this.MergeKinds (identifier : string, kinds : ExecutionInfoKind list) : ExecutionInfoKind =
        match mergedKinds.TryGetValue kinds with
        | true, kind -> kind
        | false, _ ->
            let first = List.head kinds
            let cannotMerge (other : ExecutionInfoKind) : 'Merged =
                Debug.Fail "Must be prevented by validation"
                raise (
                    InvalidOperationException
                        $"Cannot merge field '%s{identifier}' planned as {kindName first} with the same field planned as {kindName other}"
                )
            let kind =
                match first with
                | ResolveValue ->
                    for kind in kinds do
                        match kind with
                        | ResolveValue -> ()
                        | other -> cannotMerge other
                    first
                | ResolveCollection firstItem ->
                    let laterItems =
                        kinds.Tail
                        |> List.map (function
                            | ResolveCollection item -> item
                            | other -> cannotMerge other
                        )
                    ResolveCollection (this.MergeFields (firstItem, laterItems))
                | SelectFields _ ->
                    kinds
                    |> List.map (function
                        | SelectFields fields -> fields
                        | other -> cannotMerge other
                    )
                    |> this.MergeLists
                    |> SelectFields
                | ResolveAbstraction _ ->
                    let typeFields =
                        kinds
                        |> List.map (function
                            | ResolveAbstraction typeFields -> typeFields
                            | other -> cannotMerge other
                        )
                    // Each plan is read once and its fields are collected by type, in the order of the plans: looking every
                    // type up in every plan again takes time proportional to the number of plans times the number of types
                    let listsByType = Dictionary<string, ResizeArray<ExecutionInfo list>> (StringComparer.Ordinal)
                    for fieldsByType in typeFields do
                        for KeyValue (typeName, fields) in fieldsByType do
                            match listsByType.TryGetValue typeName with
                            | true, lists -> lists.Add fields
                            | false, _ -> listsByType.Add (typeName, ResizeArray [ fields ])
                    listsByType
                    |> Seq.map (fun (KeyValue (typeName, lists)) -> typeName, this.MergeLists (List.ofSeq lists))
                    |> Map.ofSeq
                    |> ResolveAbstraction
                | _ -> cannotMerge (List.item 1 kinds)
            mergedKinds.Add (kinds, kind)
            kind

    /// The fields of the selection sets of one object as one: the fields of the first in order, then the fields only the
    /// others select, each field selected more than once with its plans merged
    member this.MergeLists (lists : ExecutionInfo list list) : ExecutionInfo list =
        match lists with
        | [] -> []
        | [ fields ] -> fields
        | _ ->
            let merged = PlannedFields this
            // The ids of deferred fragments are unique only among the fragments of the selection set they come from
            let mutable takenIds = 0
            for fields in lists do
                let ids = countFragmentIds fields
                let fields = if takenIds > 0 && ids > 0 then shiftFragmentIds takenIds fields else fields
                takenIds <- takenIds + ids
                fields |> List.iter merged.Merge
            this.WithoutDirectlySelectedFields (merged.ToList ())

    /// A field selected directly on the object is executed with it, so a deferred fragment that also selects it
    /// delivers only its other fields, and whatever the fragment selects under that field is selected on the object's
    /// own field instead, wherever in the selection the fragment stands; a fragment left without fields delivers nothing
    /// and is dropped
    member this.WithoutDirectlySelectedFields (plannedFields : ExecutionInfo list) : ExecutionInfo list =
        if not (plannedFields |> List.exists isDeferredFragment) then
            plannedFields
        else
            let ownFields = PlannedFields this
            let fragments = ResizeArray<ExecutionInfo> ()
            for field in plannedFields do
                if isDeferredFragment field then fragments.Add field else ownFields.Add field
            let remainingFragments = ResizeArray<ExecutionInfo> (fragments.Count)
            for fragment in fragments do
                match fragment.Kind with
                | ResolveDeferredFragment (label, fragmentId, enabled, fragmentFields) ->
                    // Merging an overlapping field adds no identifier, so only the fields selected directly are contained
                    let overlapping, remaining =
                        fragmentFields
                        |> List.partition (fun fragmentField -> ownFields.Contains fragmentField.Identifier)
                    overlapping |> List.iter ownFields.Merge
                    match remaining with
                    | [] -> ()
                    | remaining -> remainingFragments.Add { fragment with Kind = ResolveDeferredFragment (label, fragmentId, enabled, remaining) }
                | _ -> ()
            [ yield! ownFields.ToList (); yield! remainingFragments ]

/// <summary>
/// The fields of a selection set while it is planned, in selection order, indexed by identifier, so that adding a field
/// or selecting a field again takes constant time instead of a search through the fields planned so far.
/// </summary>
and [<Sealed>] private PlannedFields
    /// <param name="merger">Merges the plans of a field selected more than once.</param>
    (merger : PlanMerger) =
    let fields = ResizeArray<ExecutionInfo> ()
    let positions = Dictionary<string, int> (StringComparer.Ordinal)
    // The later selections of the field at a position, merged into it all at once when the fields are listed
    let laterSelections = Dictionary<int, ResizeArray<ExecutionInfo>> ()

    /// Whether a field with the identifier is planned already
    member _.Contains (identifier : string) = positions.ContainsKey identifier

    /// Adds the field after the fields planned so far, even when a field with its identifier is planned already
    member _.Add (field : ExecutionInfo) =
        merger.Budget.TakeField ()
        positions.TryAdd (field.Identifier, fields.Count) |> ignore
        fields.Add field

    /// Merges the field into the field planned with the same identifier, or adds it when there is none
    member this.Merge (field : ExecutionInfo) =
        match positions.TryGetValue field.Identifier with
        | true, position ->
            merger.Budget.TakeField ()
            match laterSelections.TryGetValue position with
            | true, later -> later.Add field
            | false, _ -> laterSelections.Add (position, ResizeArray [ field ])
        | false, _ -> this.Add field

    /// The fields in selection order
    member _.ToList () = [
        for position in 0 .. fields.Count - 1 do
            match laterSelections.TryGetValue position with
            | true, later -> merger.MergeFields (fields[position], later)
            | false, _ -> fields[position]
    ]

/// <summary>
/// The fields with every deferred fragment the predicate selects replaced by its own fields, merged into the selection
/// as if the directive were absent; a fragment the predicate does not select stays among the fields as it is.
/// </summary>
/// <param name="budget">The number of fields that the merged plans may hold.</param>
/// <param name="inlines">Whether a deferred fragment is replaced by its own fields.</param>
/// <param name="fields">The fields of the selection set.</param>
let internal inlineDeferredFragments (budget : PlanBudget) (inlines : ExecutionInfo -> bool) (fields : ExecutionInfo list) =
    let isInlined (field : ExecutionInfo) =
        match field.Kind with
        | ResolveDeferredFragment _ -> inlines field
        | _ -> false
    if not (fields |> List.exists isInlined) then
        fields
    else
        let merged = PlannedFields (PlanMerger budget)
        let rec mergeFragment (fragmentFields : ExecutionInfo list) =
            for field in fragmentFields do
                match field.Kind with
                | ResolveDeferredFragment (_, _, _, nestedFields) when inlines field -> mergeFragment nestedFields
                | _ -> merged.Merge field
        for field in fields do
            match field.Kind with
            | ResolveDeferredFragment (_, _, _, fragmentFields) when inlines field -> mergeFragment fragmentFields
            | _ -> merged.Add field
        merged.ToList ()

/// Whether a plan holds deferred fragment entries, which copy the field whose selection set holds them
let private hasDeferredFragments (kind : ExecutionInfoKind) =
    match kind with
    | SelectFields fields -> fields |> List.exists isDeferredFragment
    | ResolveAbstraction typeFields -> typeFields |> Map.exists (fun _ fields -> fields |> List.exists isDeferredFragment)
    | _ -> false

/// The fields with their deferred fragment entries, nested ones included, copying the field instead
let rec private withEntriesOf (budget : PlanBudget) (field : ExecutionInfo) (fields : ExecutionInfo list) =
    fields
    |> List.map (fun entry ->
        budget.TakeField ()
        match entry.Kind with
        | ResolveDeferredFragment (label, fragmentId, enabled, fragmentFields) -> {
            field with
                Identifier = entry.Identifier
                Include = entry.Include
                Kind = ResolveDeferredFragment (label, fragmentId, enabled, withEntriesOf budget field fragmentFields)
          }
        | _ -> entry
    )

/// The plan with the deferred fragment entries of its selection set copying the field, which reuses a plan made for another field
let private withDeferredFragmentsOf (budget : PlanBudget) (field : ExecutionInfo) (kind : ExecutionInfoKind) =
    match kind with
    | SelectFields fields -> SelectFields (withEntriesOf budget field fields)
    | ResolveAbstraction typeFields -> ResolveAbstraction (typeFields |> Map.map (fun _ fields -> withEntriesOf budget field fields))
    | kind -> kind

/// <summary>
/// Compares the field of the document, the type it returns and its includer by reference: planning the selection set
/// of the field again for the same three gives the same plan.
/// </summary>
let private plannedSelectionKeyComparer =
    { new IEqualityComparer<struct (Field * OutputDef * Includer)> with
        member _.Equals (x, y) =
            let struct (xField, xReturnDef, xInclude) = x
            let struct (yField, yReturnDef, yInclude) = y
            obj.ReferenceEquals (xField, yField)
            && obj.ReferenceEquals (xReturnDef, yReturnDef)
            && obj.ReferenceEquals (xInclude, yInclude)
        member _.GetHashCode key =
            let struct (field, returnDef, includer) = key
            HashCode.Combine (
                LanguagePrimitives.PhysicalHash field,
                LanguagePrimitives.PhysicalHash returnDef,
                LanguagePrimitives.PhysicalHash includer
            ) }

/// Compares the names of a directive and of its variable, and the includer the directive restricts by reference
let private includerKeyComparer =
    { new IEqualityComparer<struct (string * string * Includer)> with
        member _.Equals (x, y) =
            let struct (xDirective, xVariable, xIncluder) = x
            let struct (yDirective, yVariable, yIncluder) = y
            obj.ReferenceEquals (xIncluder, yIncluder)
            && String.Equals (xDirective, yDirective, StringComparison.Ordinal)
            && String.Equals (xVariable, yVariable, StringComparison.Ordinal)
        member _.GetHashCode key =
            let struct (directive, variable, includer) = key
            HashCode.Combine (
                StringComparer.Ordinal.GetHashCode directive,
                StringComparer.Ordinal.GetHashCode variable,
                LanguagePrimitives.PhysicalHash includer
            ) }

/// <summary>
/// The state of planning one operation: the fragments of the document by name, the includers built so far, the plans
/// of the selection sets planned so far, and the merges of the plans of fields selected more than once.
/// </summary>
/// <remarks>
/// <para>
/// A field of an abstract type is planned once for every possible type of its parent, so without reusing the plans of
/// its selection set, nesting such fields multiplies the planning work by the number of possible types at every level:
/// a document of a few hundred characters could take hours to plan.
/// </para>
/// <para>
/// A plan is reused for the same field, return type and includer, which are compared by reference, so an includer is
/// built once for a variable and the includer of the parent. Otherwise every possible type would build its own includers
/// for the selections under it, and none of their plans would be reused.
/// </para>
/// <para>
/// A deferred fragment entry copies the field whose selection set holds it, so a reused plan gets entries copied from
/// the field reusing it, and is the same as the plan of planning the selection set again.
/// </para>
/// </remarks>
[<Sealed>]
type private PlanState
    /// <param name="ctx">The operation to plan.</param>
    /// <param name="budget">The number of fields that the plan may hold.</param>
    (ctx : PlanningContext, budget : PlanBudget) =
    let fragments = Dictionary<string, FragmentDefinition> (StringComparer.Ordinal)
    do
        for definition in ctx.Document.Definitions do
            match definition with
            // The first definition of a name wins, as validation does
            | FragmentDefinition fragment when fragment.Name.IsSome && not (fragments.ContainsKey fragment.Name.Value) ->
                fragments.Add (fragment.Name.Value, fragment)
            | _ -> ()
    let includers = Dictionary<struct (string * string * Includer), Includer> (includerKeyComparer)
    let possibleTypeNames = Dictionary<string, HashSet<string>> (StringComparer.Ordinal)

    /// The names of the object types that the abstract type can be of, listed once for all the fragments on it
    let getPossibleTypeNames (typeName : string) (abstractDef : AbstractDef) =
        match possibleTypeNames.TryGetValue typeName with
        | true, names -> names
        | false, _ ->
            let names = HashSet<string> (ctx.Schema.GetPossibleTypes abstractDef |> Seq.map _.Name, StringComparer.Ordinal)
            possibleTypeNames.Add (typeName, names)
            names

    member _.Context = ctx

    /// <summary>
    /// The type that the fields of a fragment are selected on, and the object types that a value the fragment applies to
    /// can be of, when the fragment stands in a selection set of <paramref name="parentDef"/> for <paramref name="objectDefs"/>.
    /// </summary>
    member _.NarrowTypes (typeCondition : string voption, parentDef : OutputDef, objectDefs : ObjectDef[]) =
        match typeCondition with
        | ValueNone -> struct (parentDef, objectDefs)
        | ValueSome typeName ->
            match ctx.Schema.TryFindType typeName with
            | ValueSome (Abstract abstractDef) ->
                let possibleNames = getPossibleTypeNames typeName abstractDef
                struct (abstractDef :?> OutputDef, objectDefs |> Array.filter (fun objectDef -> possibleNames.Contains objectDef.Name))
            // An object type that the value cannot be of leaves no object types, so the fragment selects nothing
            | _ -> struct (parentDef, objectDefs |> Array.filter (fun objectDef -> objectDef.Name = typeName))

    /// The fragment definition with the name
    member _.TryFindFragment (name : string) =
        match fragments.TryGetValue name with
        | true, fragment -> ValueSome fragment
        | false, _ -> ValueNone

    /// <summary>
    /// The includer of a selection with the directives under the parent includer, the same instance for the same variables
    /// and parent includer, wherever the directives stand.
    /// </summary>
    member _.GetIncluder (directives : Directive list, parentIncluder : Includer) : Includer =
        let restrict (includer : Includer) (directive : Directive) (includedWhen : bool) : Includer =
            match directive.If.Value with
            | VariableName variableName ->
                let key = struct (directive.Name, variableName, includer)
                match includers.TryGetValue key with
                | true, restricted -> restricted
                | false, _ ->
                    let condition = conditionOfVariable directive.Name variableName
                    let restricted : Includer =
                        fun variables ->
                            match includer variables with
                            | Ok true -> condition variables |> Result.map (fun value -> value = includedWhen)
                            // What is excluded already stays excluded, so the variable is not looked at: it may be null
                            | excludedOrError -> excludedOrError
                    includers.Add (key, restricted)
                    restricted
            | literal ->
                match coerceBoolInput (InlineConstant literal) with
                | Ok value when value = includedWhen -> includer
                | Ok _ -> neverIncluded
                | error -> fun _ -> error
        (parentIncluder, directives)
        ||> List.fold (fun includer directive ->
            match directive.Name with
            | "skip" -> restrict includer directive false
            | "include" -> restrict includer directive true
            | _ -> includer
        )

    /// The plans of the selection sets of fields, as their execution kinds, each with whether it holds deferred fragment entries
    member val PlannedSelections =
        Dictionary<struct (Field * OutputDef * Includer), struct (ExecutionInfoKind * bool)> (plannedSelectionKeyComparer)

    /// Merges the plans of the fields selected more than once
    member val Merger = PlanMerger budget

/// <summary>
/// The state of planning one selection set together with the fragments spread into it: the fragments already spread
/// into the object's own selection, the fragments already spread deferred, and the next id of a deferred fragment,
/// unique among the deferred fragments of the selection set.
/// </summary>
/// <remarks>
/// <para>
/// A fragment is spread once. A deferred spread never stands in for a direct spread of the same fragment, whichever
/// comes first in the document, so the two are tracked apart: a direct spread is skipped only after a direct spread,
/// a deferred spread after a spread of either kind.
/// </para>
/// <para>
/// A spread does not stand in for a spread with another includer either: the variables of a request may exclude the
/// first and include the second, so both are planned, and their fields are merged into fields that either includes.
/// </para>
/// </remarks>
type private SelectionScope = {
    VisitedFragments : HashSet<struct (string * Includer)>
    DeferredFragments : HashSet<struct (string * Includer)>
    mutable NextFragmentId : int
}

/// Compares the names of fragments, and the includers of their spreads by reference
let private spreadComparer =
    { new IEqualityComparer<struct (string * Includer)> with
        member _.Equals (x, y) =
            let struct (xName, xIncluder) = x
            let struct (yName, yIncluder) = y
            String.Equals (xName, yName, StringComparison.Ordinal) && obj.ReferenceEquals (xIncluder, yIncluder)
        member _.GetHashCode spread =
            let struct (name, includer) = spread
            HashCode.Combine (StringComparer.Ordinal.GetHashCode name, LanguagePrimitives.PhysicalHash includer) }

/// The scope of a selection set no fragment was spread into yet.
let private newScope () = {
    VisitedFragments = HashSet<struct (string * Includer)> (spreadComparer)
    DeferredFragments = HashSet<struct (string * Includer)> (spreadComparer)
    NextFragmentId = 0
}

/// <summary>
/// Whether the fragment spread is planned, recording it in the scope when it is, as documented on
/// <see cref="SelectionScope"/>.
/// </summary>
let private tryVisitSpread (scope : SelectionScope) (spreadName : string) (includer : Includer) (isDeferred : bool) =
    let spread = struct (spreadName, includer)
    if isDeferred then
        not (scope.VisitedFragments.Contains spread) && scope.DeferredFragments.Add spread
    else
        scope.VisitedFragments.Add spread

/// <summary>
/// The <c>@defer</c> directive of a fragment spread or inline fragment, when it applies as far as planning can tell.
/// </summary>
let private deferredFragmentDirective (directives : Directive list) =
    directives |> List.vtryFind (fun d -> d.Name = "defer" && isEnabledAtPlanning d)

/// <summary>
/// The <c>label</c> argument of the directive: a string literal, as validation requires, so there is none for any
/// other value.
/// </summary>
let private directiveLabel (directive : Directive) =
    directive.Arguments
    |> List.vtryFind (fun argument -> argument.Name = "label")
    |> ValueOption.bind (fun argument ->
        match argument.Value with
        | StringValue label -> ValueSome label
        | _ -> ValueNone)

/// <summary>
/// Whether the directive is enabled with the variables of a request: a literal <c>if</c> was decided by
/// <see cref="isEnabledAtPlanning"/>, so only an <c>if</c> given through a variable is evaluated here, the same way
/// the execution engine evaluates it for a deferred field.
/// </summary>
let private directiveEnabledAtExecution (directive : Directive) : Includer =
    match directive.Arguments |> List.vtryFind (fun argument -> argument.Name = "if") with
    | ValueSome { Value = VariableName name } ->
        fun variables ->
            match variables.TryGetValue name with
            | true, (:? bool as enabled) -> Ok enabled
            | _ -> Ok true
    | _ -> alwaysIncluded

/// The next id of a deferred fragment of the selection set.
let private allocateFragmentId (scope : SelectionScope) =
    let fragmentId = scope.NextFragmentId
    scope.NextFragmentId <- fragmentId + 1
    fragmentId

/// The plan entry delivering the fields of a deferred fragment as one payload of the object containing them; it
/// stands among that object's fields under an identifier no field can have
let private deferredFragmentEntry (directive : Directive) (fragmentId : int) (info : ExecutionInfo) (fragmentFields : ExecutionInfo list) =
    { info with
        Identifier = deferredFragmentIdentifier fragmentId
        Kind = ResolveDeferredFragment (directiveLabel directive, fragmentId, directiveEnabledAtExecution directive, fragmentFields) }

let rec private plan (state : PlanState) (info : ExecutionInfo) : ExecutionInfo =
    match info.ReturnDef with
    | Leaf _ -> info
    | SubscriptionObject _
    | Object _
    | Abstract _ -> planFieldSelection state info
    | Nullable returnDef ->
        let inner = plan state { info with ParentDef = info.ReturnDef; ReturnDef = downcast returnDef }
        { inner with IsNullable = true }
    | List returnDef ->
        // We dont yet know the indices of our elements so we append a dummy value on
        let inner = plan state { info with ParentDef = info.ReturnDef; ReturnDef = downcast returnDef; }
        { info with Kind = ResolveCollection inner }
    | returnDef ->
        Debug.Fail "Must be prevented by validation"
        raise (
            NotSupportedException
                $"Field '%s{info.Identifier}' returns the type definition '{returnDef}' implemented by '%s{returnDef.GetType().FullName}', which is not supported by query planning"
        )

/// <summary>
/// The plan of the selection set of a field returning an object or an abstract type, reused for the same field, return
/// type and includer, as documented on <see cref="PlanState"/>.
/// </summary>
and private planFieldSelection (state : PlanState) (info : ExecutionInfo) : ExecutionInfo =
    let key = struct (info.Ast, info.ReturnDef, info.Include)
    match state.PlannedSelections.TryGetValue key with
    | true, struct (kind, false) -> { info with Kind = kind }
    | true, struct (kind, true) -> { info with Kind = withDeferredFragmentsOf state.Merger.Budget info kind }
    | false, _ ->
        let planned =
            match info.ReturnDef with
            | Abstract abstractDef ->
                let objectDefs = state.Context.Schema.GetPossibleTypes abstractDef
                planAbstraction state info.Ast.SelectionSet info (newScope ()) info.ReturnDef objectDefs
            | _ -> planSelection state info.Ast.SelectionSet info (newScope ())
        state.PlannedSelections.Add (key, struct (planned.Kind, hasDeferredFragments planned.Kind))
        planned

/// The plan of a field, delivered as its directives say
and private planField (state : PlanState) (info : ExecutionInfo) : ExecutionInfo =
    let executionPlan = plan state info
    match info.Ast with
    | Deferred -> { executionPlan with Kind = ResolveDeferred executionPlan }
    | Live -> { executionPlan with Kind = ResolveLive executionPlan }
    | Streamed mode -> { executionPlan with Kind = ResolveStreamed (executionPlan, mode) }
    | Planned -> executionPlan

and private planSelection (state : PlanState) (selectionSet: Selection list) (info: ExecutionInfo) (scope : SelectionScope) : ExecutionInfo =
    let ctx = state.Context
    let parentDef = downcast info.ReturnDef
    let fields = PlannedFields state.Merger
    /// The fields of a fragment merged into the object's selection, or, when the fragment is deferred, delivered
    /// later as one payload of the object; the entry carries the fragment's own includer, so `@skip`/`@include` on
    /// the spread or inline fragment decide whether it is delivered at all
    let addFragmentFields (fragmentInfo : ExecutionInfo) (directives : Directive list) (fragmentFields : ExecutionInfo list) =
        match deferredFragmentDirective directives with
        | ValueSome directive -> fields.Add (deferredFragmentEntry directive (allocateFragmentId scope) fragmentInfo fragmentFields)
        | ValueNone -> fragmentFields |> List.iter fields.Merge
    for selection in selectionSet do
        let includer = state.GetIncluder (selection.Directives, info.Include)
        let updatedInfo = { info with Include = includer }
        match selection with
        | Field field -> objectInfo ctx parentDef field includer |> planField state |> fields.Merge
        | FragmentSpread spread ->
            // A fragment already found is not spread again
            if tryVisitSpread scope spread.Name includer (deferredFragmentDirective spread.Directives).IsSome then
                match state.TryFindFragment spread.Name with
                | ValueSome fragment when doesFragmentTypeApply ctx.Schema fragment parentDef ->
                    // Retrieve fragment data just as it was normal selection set
                    // TODO: Check if the path is correctly defined
                    let fragmentInfo = planSelection state fragment.SelectionSet updatedInfo scope
                    addFragmentFields updatedInfo spread.Directives (getSelectionFrag fragmentInfo.Kind)
                | _ -> ()
        | InlineFragment fragment when doesFragmentTypeApply ctx.Schema fragment parentDef ->
            // retrieve fragment data just as it was normal selection set
            let fragmentInfo = planSelection state fragment.SelectionSet updatedInfo scope
            addFragmentFields updatedInfo fragment.Directives (getSelectionFrag fragmentInfo.Kind)
        | InlineFragment _ -> ()
    { info with Kind = SelectFields (state.Merger.WithoutDirectlySelectedFields (fields.ToList ())) }

/// <summary>
/// The plan of a selection set of an abstract type: of a field returning that type, or of a fragment within such a
/// selection set, which applies to <paramref name="objectDefs"/> only.
/// </summary>
and private planAbstraction
    (state : PlanState)
    (selectionSet : Selection list)
    (info : ExecutionInfo)
    (scope : SelectionScope)
    (parentDef : OutputDef)
    (objectDefs : ObjectDef[])
    : ExecutionInfo =
    let ctx = state.Context
    let typeFields = Dictionary<string, PlannedFields> (StringComparer.Ordinal)
    let fieldsOfType (typeName : string) =
        match typeFields.TryGetValue typeName with
        | true, fields -> fields
        | false, _ ->
            let fields = PlannedFields state.Merger
            typeFields.Add (typeName, fields)
            fields
    /// The fields of a fragment merged into every type's selection, or, when the fragment is deferred, delivered
    /// later as one payload of the object, whatever its concrete type turns out to be
    let addFragmentFields (fragmentInfo : ExecutionInfo) (directives : Directive list) (fragmentFields : Map<string, ExecutionInfo list>) =
        match deferredFragmentDirective directives with
        | ValueSome directive ->
            let fragmentId = allocateFragmentId scope
            // One entry per concrete type, appended to that type's fields: an entry's identifier is no field's, so
            // there is nothing to merge
            for KeyValue (typeName, fields) in fragmentFields do
                (fieldsOfType typeName).Add (deferredFragmentEntry directive fragmentId fragmentInfo fields)
        | ValueNone ->
            for KeyValue (typeName, fields) in fragmentFields do
                let typeFields = fieldsOfType typeName
                fields |> List.iter typeFields.Merge
    /// The selection set of a fragment is planned for the object types that the fragments around it and its own type
    /// condition leave
    let planFragment (fragmentInfo : ExecutionInfo) (directives : Directive list) (fragment : FragmentDefinition) =
        let struct (fragmentParentDef, fragmentObjectDefs) = state.NarrowTypes (fragment.TypeCondition, parentDef, objectDefs)
        let planned = planAbstraction state fragment.SelectionSet fragmentInfo scope fragmentParentDef fragmentObjectDefs
        addFragmentFields fragmentInfo directives (getAbstractionFrag planned.Kind)
    for selection in selectionSet do
        let includer = state.GetIncluder (selection.Directives, info.Include)
        let innerData = { info with Include = includer }
        match selection with
        | Field field ->
            for objectDef in objectDefs do
                abstractionInfo ctx parentDef objectDef field includer
                |> Option.iter (fun fieldInfo -> planField state fieldInfo |> (fieldsOfType objectDef.Name).Merge)
        | FragmentSpread spread ->
            // A fragment already found is not spread again
            if tryVisitSpread scope spread.Name includer (deferredFragmentDirective spread.Directives).IsSome then
                match state.TryFindFragment spread.Name with
                | ValueSome fragment -> planFragment innerData spread.Directives fragment
                | ValueNone -> ()
        | InlineFragment fragment -> planFragment innerData fragment.Directives fragment
    // Always return ResolveAbstraction kind, even for empty maps.
    // An empty map is a valid state representing "no fields selected for this type condition."
    let plannedTypeFields =
        typeFields
        |> Seq.map (fun (KeyValue (typeName, fields)) -> typeName, state.Merger.WithoutDirectlySelectedFields (fields.ToList ()))
        |> Map.ofSeq
    { info with Kind = ResolveAbstraction plannedTypeFields }

let private planVariables (schema: ISchema) (operation: OperationDefinition) =
    operation.VariableDefinitions
    |> List.map (fun vdef ->
        let vname = vdef.VariableName
        match Values.tryConvertAst schema vdef.Type with
        | ValueNone ->
            Debug.Fail "Must be prevented by validation"
            raise (MalformedGQLQueryException $"GraphQL query defined variable '$%s{vname}' of type '%s{vdef.Type.ToString()}' which is not known in the current schema")
        | ValueSome (:? InputDef as idef) ->
            { VarDef.Name = vname; TypeDef = idef; DefaultValue = vdef.DefaultValue }
        | ValueSome tdef ->
            Debug.Fail "Must be prevented by validation"
            raise (MalformedGQLQueryException $"GraphQL query defined variable '$%s{vname}' of type '%s{tdef.ToString()}' which is not an input type definition"))

/// <summary>
/// Plans the operation, and raises a <see cref="PlanTooLargeException"/> when the plan would hold more fields.
/// </summary>
let internal planOperationWithin (maxFields : int) (ctx : PlanningContext) : ExecutionPlan =
    // Create artificial plan info to start with
    let rootInfo = {
        Identifier = null
        Kind = Unchecked.defaultof<ExecutionInfoKind>
        Ast = Unchecked.defaultof<Field>
        ParentDef = ctx.RootDef
        ReturnDef = ctx.RootDef
        Definition = Unchecked.defaultof<FieldDef>
        Include = alwaysIncluded
        IsNullable = false }
    let resolvedInfo = planSelection (PlanState (ctx, PlanBudget maxFields)) ctx.Operation.SelectionSet rootInfo (newScope ())
    let fields =
        match resolvedInfo.Kind with
        | SelectFields tf -> tf
        | kind -> raise (InvalidOperationException $"Expected the operation root to be planned as {nameof SelectFields}, but it was planned as {kindName kind}")
    let variables = planVariables ctx.Schema ctx.Operation
    match ctx.Operation.OperationType with
    | Query ->
        { DocumentId = ctx.DocumentId
          Operation = ctx.Operation
          RootDef = ctx.Schema.Query
          Fields = fields
          Variables = variables
          Strategy = Parallel
          Metadata = ctx.Metadata }
    | Mutation ->
        match ctx.Schema.Mutation with
        | ValueSome mutationDef ->
            { DocumentId = ctx.DocumentId
              Operation = ctx.Operation
              RootDef = mutationDef
              Fields = fields
              Variables = variables
              Strategy = Sequential
              Metadata = ctx.Metadata }
        | ValueNone ->
            Debug.Fail "Must be prevented by validation"
            raise (
                MalformedGQLQueryException
                    "Operation to be executed is of type mutation, but no mutation root object was defined in current schema"
            )
    | Subscription ->
        match ctx.Schema.Subscription with
        | ValueSome subscriptionDef ->
            { DocumentId = ctx.DocumentId
              Operation = ctx.Operation
              RootDef = subscriptionDef
              Fields = fields
              Variables = variables
              Strategy = Sequential
              Metadata = ctx.Metadata }
        | ValueNone ->
            Debug.Fail "Must be prevented by validation"
            raise (
                MalformedGQLQueryException
                    "Operation to be executed is of type subscription, but no subscription root object was defined in the current schema"
            )

let internal planOperation (ctx : PlanningContext) : ExecutionPlan = planOperationWithin DocumentLimitsDefaults.MaxPlannedFields ctx
