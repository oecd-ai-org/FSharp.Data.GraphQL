// The MIT License (MIT)
// Copyright (c) 2016 Bazinga Technologies Inc

namespace FSharp.Data.GraphQL.Validation

open System
open System.Collections.Generic
open System.Linq
open System.Text.Json.Serialization
open FSharp.Data.GraphQL
open FSharp.Data.GraphQL.Ast
open FSharp.Data.GraphQL.Extensions
open FSharp.Data.GraphQL.Types
open FSharp.Data.GraphQL.Types.Patterns
open FSharp.Data.GraphQL.Types.Introspection
open FSharp.Data.GraphQL.Validation.ValidationResult
open FsToolkit.ErrorHandling

module Types =

    let private asOutputDef (tdef : TypeDef) =
        match tdef with
        | :? OutputDef as output -> ValueSome output
        | _ -> ValueNone

    let private isOptionalInputField (field : InputFieldDef) =
        match field.TypeDef with
        | Nullable _ -> true
        | _ -> field.DefaultValue.IsSome || field.IsSkippable

    let private areFieldArgumentsCompatible (objArgs : InputFieldDef[]) (ifaceArgs : InputFieldDef[]) =
        let objectArguments = objArgs |> Array.map (fun arg -> arg.Name, arg) |> Map.ofArray
        let interfaceArguments = ifaceArgs |> Array.map (fun arg -> arg.Name, arg) |> Map.ofArray

        let hasCompatibleInterfaceArguments =
            ifaceArgs
            |> Array.forall (fun ifaceArg ->
                match Map.tryFind ifaceArg.Name objectArguments with
                | Some objArg -> objArg.TypeDef = ifaceArg.TypeDef
                | None -> false)

        let hasOptionalExtraObjectArguments =
            objArgs
            |> Array.forall (fun objArg ->
                match Map.tryFind objArg.Name interfaceArguments with
                | Some ifaceArg -> objArg.TypeDef = ifaceArg.TypeDef
                | None -> isOptionalInputField objArg)

        hasCompatibleInterfaceArguments && hasOptionalExtraObjectArguments

    let rec private isOutputSubtype (objType : OutputDef) (ifaceType : OutputDef) =
        match objType, ifaceType with
        | Nullable objInner, Nullable ifaceInner ->
            match asOutputDef objInner, asOutputDef ifaceInner with
            | ValueSome objOutput, ValueSome ifaceOutput -> isOutputSubtype objOutput ifaceOutput
            | _ -> false
        | Nullable _, _ -> false
        | _, Nullable ifaceInner ->
            match asOutputDef ifaceInner with
            | ValueSome ifaceOutput -> isOutputSubtype objType ifaceOutput
            | _ -> false
        | List objInner, List ifaceInner ->
            match asOutputDef objInner, asOutputDef ifaceInner with
            | ValueSome objOutput, ValueSome ifaceOutput -> isOutputSubtype objOutput ifaceOutput
            | _ -> false
        | List _, _
        | _, List _ -> false
        | _ when objType = ifaceType -> true
        | (:? ObjectDef as objObject), (:? InterfaceDef as ifaceInterface) ->
            objObject.Implements |> Array.exists ((=) ifaceInterface)
        | (:? ObjectDef as objObject), (:? UnionDef as ifaceUnion) ->
            ifaceUnion.Options |> Array.exists ((=) objObject)
        | _ -> false

    let private isFieldImplementationCompatible (objField : FieldDef) (ifaceField : FieldDef) =
        objField.Name = ifaceField.Name
        && areFieldArgumentsCompatible objField.Args ifaceField.Args
        && isOutputSubtype objField.TypeDef ifaceField.TypeDef

    let validateImplements (objdef : ObjectDef) (idef : InterfaceDef) =
        let objectFields = objdef.Fields
        let errors =
            idef.Fields
            |> Array.fold
                (fun acc f ->
                    match Map.tryFind f.Name objectFields with
                    | None ->
                        $"'%s{f.Name}' field is defined by interface '%s{idef.Name}', but not implemented in object '%s{objdef.Name}'"
                        :: acc
                    | Some objf when isFieldImplementationCompatible objf f -> acc
                    | Some _ ->
                        $"'%s{objdef.Name}.%s{f.Name}' field signature does not match it's definition in interface '%s{idef.Name}'"
                        :: acc)
                []
        match errors with
        | [] -> Success
        | err -> ValidationError err

    let validateType typedef =
        match typedef with
        | Scalar _ -> Success
        | Object objdef ->
            let nonEmptyResult =
                if objdef.Fields.Count > 0 then
                    Success
                else
                    ValidationError [ $"'%s{objdef.Name}' must have at least one field defined" ]
            let implementsResult =
                objdef.Implements
                |> ValidationResult.collect (validateImplements objdef)
            nonEmptyResult @@ implementsResult
        | InputObject indef ->
            let nonEmptyResult =
                if indef.Fields.Length > 0 then
                    Success
                else
                    ValidationError [ $"'%s{indef.Name}' must have at least one field defined" ]
            nonEmptyResult
        | Union uniondef ->
            let nonEmptyResult =
                if uniondef.Options.Length > 0 then
                    Success
                else
                    ValidationError [
                        $"'%s{uniondef.Name}' must have at least one type definition option"
                    ]
            nonEmptyResult
        | Enum enumdef ->
            let nonEmptyResult =
                if enumdef.Options.Length > 0 then
                    Success
                else
                    ValidationError [ $"'%s{enumdef.Name}' must have at least one enum value defined" ]
            nonEmptyResult
        | Interface idef ->
            let nonEmptyResult =
                if idef.Fields.Length > 0 then
                    Success
                else
                    ValidationError [ $"'%s{idef.Name}' must have at least one field defined" ]
            nonEmptyResult
        | InputCustom _ -> Success
        | _ -> failwithf "Unexpected value of typedef: %O" typedef

    let validateTypeMap (namedTypes : TypeMap) : ValidationResult<string> =
        namedTypes.ToSeq ()
        |> Seq.fold (fun acc (_, namedDef) -> acc @@ validateType namedDef) Success

module Ast =

    type MetaTypeFieldInfo = { Name : string; ArgumentNames : string[] }

    let private metaTypeFields =
        seq {
            { Name = "__type"; ArgumentNames = [| "name" |] }
            { Name = "__schema"; ArgumentNames = [||] }
            { Name = "__typename"; ArgumentNames = [||] }
        }
        |> Seq.map (fun x -> x.Name, x)
        |> Map.ofSeq

    let rec private tryGetSchemaTypeByRef (schemaTypes : Map<string, IntrospectionType>) (tref : IntrospectionTypeRef) =
        match tref.Kind with
        | TypeKind.NON_NULL
        | TypeKind.LIST when tref.OfType.IsSome -> tryGetSchemaTypeByRef schemaTypes tref.OfType.Value
        | _ ->
            tref.Name
            |> ValueOption.bind (schemaTypes.TryFind >> ValueOption.ofOption)

    type SchemaInfo = {
        SchemaTypes : Map<string, IntrospectionType>
        QueryType : IntrospectionType voption
        SubscriptionType : IntrospectionType voption
        MutationType : IntrospectionType voption
        Directives : IntrospectionDirective[]
    } with

        member x.TryGetTypeByRef (tref : IntrospectionTypeRef) = tryGetSchemaTypeByRef x.SchemaTypes tref
        static member FromIntrospectionSchema (schema : IntrospectionSchema) =
            let schemaTypes = schema.Types |> Seq.map (fun x -> x.Name, x) |> Map.ofSeq
            {
                SchemaTypes = schema.Types |> Seq.map (fun x -> x.Name, x) |> Map.ofSeq
                QueryType = tryGetSchemaTypeByRef schemaTypes schema.QueryType
                MutationType =
                    schema.MutationType
                    |> ValueOption.bind (tryGetSchemaTypeByRef schemaTypes)
                SubscriptionType =
                    schema.SubscriptionType
                    |> ValueOption.bind (tryGetSchemaTypeByRef schemaTypes)
                Directives = schema.Directives
            }
        member x.TryGetOperationType (ot : OperationType) =
            match ot with
            | Query -> x.QueryType
            | Mutation -> x.MutationType
            | Subscription -> x.SubscriptionType
        member x.TryGetTypeByName (name : string) = x.SchemaTypes.TryFind (name)
        member x.TryGetInputType (input : InputType) =
            match input with
            | NamedType name ->
                x.TryGetTypeByName (name)
                |> Option.bind (fun x ->
                    match x.Kind with
                    | TypeKind.INPUT_OBJECT
                    | TypeKind.SCALAR
                    | TypeKind.ENUM -> Some x
                    | _ -> None)
                |> Option.map IntrospectionTypeRef.Named
            | ListType inner ->
                x.TryGetInputType (inner)
                |> Option.map IntrospectionTypeRef.List
            | NonNullType inner ->
                x.TryGetInputType (inner)
                |> Option.map IntrospectionTypeRef.NonNull

    /// Contains information about the selection in a field or a fragment, with related GraphQL schema type information.
    and SelectionInfo = {
        /// Contains the information about the field inside the selection set of the parent type.
        Field : Field
        /// Contains the reference to tye field type in the schema.
        FieldType : IntrospectionTypeRef voption
        /// Contains the reference to the parent type of the current field in the schema.
        ParentType : IntrospectionType
        /// If the field is inside a fragment selection, gets the reference to the fragment type of the current field in the schema.
        FragmentType : IntrospectionType voption
        /// In case this field is part of a selection of a fragment spread, gets the name of the fragment spread.
        FragmentSpreadName : string voption
        /// Contains the selection info of this field, if it is an Object, Interface or Union type.
        SelectionSet : SelectionInfo list
        /// In case the schema definition fo this field has input values, gets information about the input values of the field in the schema.
        InputValues : IntrospectionInputVal[]
        /// Contains the path of the field in the document.
        Path : FieldPath
    } with

        /// If the field has an alias, return its alias. Otherwise, returns its name.
        member x.AliasOrName = x.Field.AliasOrName
        /// If the field is inside a selection of a fragment definition, returns the fragment type containing the field.
        /// Otherwise, return the parent type in the schema definition.
        member x.FragmentOrParentType = x.FragmentType |> ValueOption.defaultValue x.ParentType

    /// Contains information about an operation definition in the document, with related GraphQL schema type information.
    type OperationDefinitionInfo = {
        /// Returns the definition from the parsed document.
        Definition : OperationDefinition
        /// Returns the selection information about the operation, with related GraphQL schema type information.
        SelectionSet : SelectionInfo list
    } with

        /// Returns the name of the operation definition, if it does have a name.
        member x.Name = x.Definition.Name

    /// Contains information about a fragment definition in the document, with related GraphQL schema type information.
    type FragmentDefinitionInfo = {
        /// Returns the definition from the parsed document.
        Definition : FragmentDefinition
        /// Returns the selection information about the fragment, with related GraphQL schema type information.
        SelectionSet : SelectionInfo list
    } with

        /// Returns the name of the fragment definition, if it does have a name.
        member x.Name = x.Definition.Name

    /// Contains information about a definition in the document, with related GraphQL schema type information.
    type DefinitionInfo =
        | OperationDefinitionInfo of OperationDefinitionInfo
        | FragmentDefinitionInfo of FragmentDefinitionInfo

        /// Returns the definition from the parsed definition in the document.
        member x.Definition =
            match x with
            | OperationDefinitionInfo x -> OperationDefinition x.Definition
            | FragmentDefinitionInfo x -> FragmentDefinition x.Definition
        /// Returns the name of the definition, if it does have a name.
        member x.Name = x.Definition.Name
        /// Returns the selection information about the definition, with related GraphQL schema type information.
        member x.SelectionSet =
            match x with
            | OperationDefinitionInfo x -> x.SelectionSet
            | FragmentDefinitionInfo x -> x.SelectionSet
        /// Returns the directives from the parsed definition in the document.
        member x.Directives =
            match x with
            | OperationDefinitionInfo x -> x.Definition.Directives
            | FragmentDefinitionInfo x -> x.Definition.Directives

    /// The validation  context used to run validations against a parsed document.
    /// It should have the schema type information, the original document and the definition information about the original document.
    type ValidationContext = {
        /// Gets information about all definitions in the original document, including related GraphQL schema type information for them.
        Definitions : DefinitionInfo list
        /// Gets information about the schema which the document is validated against.
        Schema : SchemaInfo
        /// Gets the document that is being validated.
        Document : Document
        /// Gets the named fragments whose spreads are inlined, by name: all of them except the ones that form a cycle.
        InlinableFragments : IReadOnlyDictionary<string, FragmentDefinition>
    } with

        /// Gets the information about all the operations in the original document, including related GraphQL schema type information for them.
        member x.OperationDefinitions =
            x.Definitions
            |> List.vchoose (function
                | OperationDefinitionInfo x -> ValueSome x
                | _ -> ValueNone)
        /// Gets the information about all the fragments in the original document, including related GraphQL schema type information for them.
        member x.FragmentDefinitions =
            x.Definitions
            |> List.vchoose (function
                | FragmentDefinitionInfo x -> ValueSome x
                | _ -> ValueNone)

    /// Contains information about a fragment type and its related GraphQL schema type.
    type FragmentTypeInfo =
        | Inline of typeCondition : IntrospectionType
        | Spread of name : string * directives : Directive list * typeCondition : IntrospectionType

        /// Gets the schema type related to the type condition of this fragment.
        member x.TypeCondition =
            match x with
            | Inline fragType -> fragType
            | Spread (_, _, fragType) -> fragType
        /// In case this fragment is a fragment spread, get its name.
        member x.Name =
            match x with
            | Inline _ -> ValueNone
            | Spread (name, _, _) -> ValueSome name

    type SelectionInfoContext = {
        Schema : SchemaInfo
        /// The fragments whose spreads are inlined, by name
        Fragments : IReadOnlyDictionary<string, FragmentDefinition>
        ParentType : IntrospectionType
        FragmentType : FragmentTypeInfo voption
        Path : FieldPath
        SelectionSet : Selection list
    } with

        member x.FragmentOrParentType =
            x.FragmentType
            |> ValueOption.map _.TypeCondition
            |> ValueOption.defaultValue x.ParentType

    let private tryFindInArrayOption (finder : 'T -> bool) = ValueOption.bind (Array.vtryFind finder)

    /// <summary>
    /// Compares fields of the document along with the types that they are selected on. Selections with the same identity
    /// pass or fail a check alike, however many fragment spreads bring the field into them.
    /// </summary>
    /// <remarks>
    /// The field is compared by reference, as equal fields written twice are two selections of the document. The type is
    /// part of the identity because a document built in code may select one field object on different types.
    /// </remarks>
    let private selectedFieldComparer =
        HashIdentity.FromFunctions<struct (Field * string * bool)>
            // The netstandard2.0 build has no System.HashCode, so the hash is that of a tuple of the parts
            (fun struct (field, typeName, inFragment) ->
                let parts = struct (LanguagePrimitives.PhysicalHash field, StringComparer.Ordinal.GetHashCode typeName, inFragment)
                parts.GetHashCode ()
            )
            (fun struct (field, typeName, inFragment) struct (otherField, otherTypeName, otherInFragment) ->
                LanguagePrimitives.PhysicalEquality field otherField
                && inFragment = otherInFragment
                && String.Equals (typeName, otherTypeName, StringComparison.Ordinal)
            )

    let private selectedField (selection : SelectionInfo) =
        struct (selection.Field, selection.FragmentOrParentType.Name, selection.FragmentType.IsSome)

    /// <summary>
    /// Makes a check of a selected field, whose errors are all about the selection itself, run only once for each field.
    /// </summary>
    /// <remarks>
    /// <para>
    /// A fragment brings its fields into every selection set that spreads it, so checking each selection costs the number of
    /// spreads times the size of a field, such as that of its arguments, and the document limits do not bound that product.
    /// </para>
    /// <para>
    /// The selections of a field on one type pass or fail alike and differ only in the path, so the errors of a field that
    /// fails are reported for every selection of it, each with the path of the selection.
    /// </para>
    /// </remarks>
    let private checkOncePerField (ctx : ValidationContext) (check : SelectionInfo -> ValidationResult<GQLProblemDetails>) =
        if ctx.InlinableFragments.Count = 0 then
            // Only a spread brings a field into another selection set, so without fragments there is nothing to remember
            check
        else
            let results = Dictionary<struct (Field * string * bool), ValidationResult<GQLProblemDetails>> (selectedFieldComparer)
            fun (selection : SelectionInfo) ->
                let field = selectedField selection
                match results.TryGetValue field with
                | true, Success -> Success
                | true, ValidationError errors ->
                    let path = Include (List.rev selection.Path)
                    errors
                    |> ErrorLimit.truncate
                    |> List.map (fun error -> { error with Path = path })
                    |> ValidationError
                | false, _ ->
                    let result = check selection
                    results.Add (field, result)
                    result

    /// Checks every selection of the document: for the checks that cost no more than remembering their results
    let private onEverySelection (ctx : ValidationContext) (check : SelectionInfo -> ValidationResult<GQLProblemDetails>) =
        let rec traverseSelections (selection : SelectionInfo) =
            let result = check selection
            match selection.SelectionSet with
            | [] -> result
            // A field without errors takes nothing from the limit, so the collector of the fields under it is enough
            | selectionSet when result.IsSuccess -> selectionSet |> ValidationResult.collect traverseSelections
            | selectionSet ->
                // A single collector gathers the errors of a field and those of the fields under it, so that they share the
                // limit on errors: when their results are joined instead, every level can find as many errors as it allows
                seq {
                    result
                    selectionSet |> ValidationResult.collect traverseSelections
                }
                |> ValidationResult.collect id
        ctx.Definitions
        |> ValidationResult.collect (fun def ->
            def.SelectionSet
            |> ValidationResult.collect traverseSelections)

    /// Checks every selected field of the document, each once however many fragment spreads select it
    let private onAllSelections (ctx : ValidationContext) (onSelection : SelectionInfo -> ValidationResult<GQLProblemDetails>) =
        onEverySelection ctx (checkOncePerField ctx onSelection)

    let rec private getFragSelectionSetInfo
        (visitedFragments : string list)
        (fragmentTypeInfo : FragmentTypeInfo)
        (fragmentSelectionSet : Selection list)
        (parentCtx : SelectionInfoContext)
        =
        match fragmentTypeInfo with
        | Inline fragType ->
            let fragCtx = {
                parentCtx with
                    ParentType = parentCtx.FragmentOrParentType
                    FragmentType = ValueSome (Inline fragType)
                    SelectionSet = fragmentSelectionSet
            }
            getSelectionSetInfo visitedFragments fragCtx
        | Spread (fragName, _, _) when List.contains fragName visitedFragments -> []
        | Spread (fragName, directives, fragType) ->
            let fragCtx = {
                parentCtx with
                    ParentType = parentCtx.FragmentOrParentType
                    FragmentType = ValueSome (Spread (fragName, directives, fragType))
                    SelectionSet = fragmentSelectionSet
            }
            getSelectionSetInfo (fragName :: visitedFragments) fragCtx

    and private getSelectionSetInfo (visitedFragments : string list) (ctx : SelectionInfoContext) : SelectionInfo list =
        // When building the selection info, we should not raise any error when a type referred by the document
        // is not found in the schema. Not found types are validated in another validation, without the need of the
        // selection info to do it. Info types are helpers to validate against their schema types when the match is found.
        // Because of that, whenever a field or fragment type does not have a matching type in the schema, we skip the selection production.
        ctx.SelectionSet
        |> List.collect (function
            | Field field ->
                let introspectionField =
                    ctx.FragmentOrParentType.Fields
                    |> tryFindInArrayOption (fun f -> f.Name = field.Name)
                let inputValues = introspectionField |> ValueOption.map (fun f -> f.Args)
                let fieldTypeRef = introspectionField |> ValueOption.map (fun f -> f.Type)
                let fieldPath = box field.AliasOrName :: ctx.Path
                let fieldSelectionSet =
                    voption {
                        let! fieldTypeRef = fieldTypeRef
                        let! fieldType = ctx.Schema.TryGetTypeByRef fieldTypeRef
                        let fieldCtx = {
                            ctx with
                                ParentType = fieldType
                                FragmentType = ValueNone
                                Path = fieldPath
                                SelectionSet = field.SelectionSet
                        }
                        return getSelectionSetInfo visitedFragments fieldCtx
                    }
                    |> ValueOption.defaultValue []
                {
                    Field = field
                    SelectionSet = fieldSelectionSet
                    FieldType = fieldTypeRef
                    ParentType = ctx.ParentType
                    FragmentType = ctx.FragmentType |> ValueOption.map _.TypeCondition
                    FragmentSpreadName = ctx.FragmentType |> ValueOption.bind _.Name
                    InputValues = inputValues |> ValueOption.defaultValue [||]
                    Path = fieldPath
                }
                |> List.singleton
            | InlineFragment inlineFrag ->
                // An inline fragment without a type condition applies to its parent type
                let fragType =
                    match inlineFrag.TypeCondition with
                    | ValueSome typeCondition -> ctx.Schema.TryGetTypeByName typeCondition |> ValueOption.ofOption
                    | ValueNone -> ValueSome ctx.FragmentOrParentType
                fragType
                |> ValueOption.map (fun fragType -> getFragSelectionSetInfo visitedFragments (Inline fragType) inlineFrag.SelectionSet ctx)
                |> ValueOption.defaultValue List.empty
            | FragmentSpread fragSpread ->
                voption {
                    let! fragDef =
                        match ctx.Fragments.TryGetValue fragSpread.Name with
                        | true, fragDef -> ValueSome fragDef
                        | false, _ -> ValueNone
                    let! typeCondition = fragDef.TypeCondition
                    let! fragType = ctx.Schema.TryGetTypeByName typeCondition
                    let fragType = Spread (fragSpread.Name, fragSpread.Directives, fragType)
                    return getFragSelectionSetInfo visitedFragments fragType fragDef.SelectionSet ctx
                }
                |> ValueOption.defaultValue List.empty)

    let private getOperationDefinitions (ast : Document) =
        ast.Definitions
        |> List.vchoose (function
            | OperationDefinition x -> ValueSome x
            | _ -> ValueNone)

    let private getFragmentDefinitions (ast : Document) =
        ast.Definitions
        |> List.vchoose (function
            | FragmentDefinition x when x.Name.IsSome -> ValueSome x
            | _ -> ValueNone)

    /// The named fragments of the document by name. As in fragment spread resolution, the first definition of a name wins.
    let private getFragmentsByName (fragmentDefinitions : FragmentDefinition list) =
        let fragments = Dictionary<string, FragmentDefinition> (StringComparer.Ordinal)
        for fragment in fragmentDefinitions do
            if not (fragments.ContainsKey fragment.Name.Value) then
                fragments.Add (fragment.Name.Value, fragment)
        fragments

    /// The size of a selection set before its fragment spreads are inlined.
    [<Struct>]
    type private SelectionSetShape = {
        /// The number of fields, inline fragments and fragment spreads, nested ones included, of their directives and of the arguments of those.
        Selections : int64
        /// The deepest nesting level; the selection set itself is level 1, and each field selection set, inline fragment, fragment spread, and list or object of an argument adds one.
        Depth : int
        /// The fragment spreads with the level of the selection set that contains each of them.
        Spreads : ResizeArray<struct (string * int)>
    }

    /// Whether the value is a list or an object, which hold other values
    let private holdsValues (value : InputValue) =
        match value with
        | ListValue _
        | ObjectValue _ -> true
        | _ -> false

    /// The number of lists and objects that hold one another in the value, found with a stack instead of by recursion
    let private valueDepth (value : InputValue) =
        let mutable deepest = 0
        if holdsValues value then
            // Only lists and objects are put on the stack, so a list of many numbers takes no memory here
            let pending = Stack<struct (InputValue * int)> ()
            pending.Push (struct (value, 1))
            while pending.Count > 0 do
                let struct (current, depth) = pending.Pop ()
                deepest <- max deepest depth
                match current with
                | ListValue items ->
                    for item in items do
                        if holdsValues item then
                            pending.Push (struct (item, depth + 1))
                | ObjectValue fields ->
                    fields
                    |> Map.iter (fun _ field ->
                        if holdsValues field then
                            pending.Push (struct (field, depth + 1))
                    )
                | _ -> ()
        deepest

    let private argumentsDepth (arguments : Argument list) =
        let mutable deepest = 0
        for argument in arguments do
            deepest <- max deepest (valueDepth argument.Value)
        deepest

    let private directivesDepth (directives : Directive list) =
        let mutable deepest = 0
        for directive in directives do
            deepest <- max deepest (argumentsDepth directive.Arguments)
        deepest

    /// The number of list and non-null types around the named type
    let private typeDepth (inputType : InputType) =
        let mutable current = inputType
        let mutable depth = 0
        let mutable isNamed = false
        while not isNamed do
            match current with
            | ListType inner
            | NonNullType inner ->
                current <- inner
                depth <- depth + 1
            | NamedType _ -> isNamed <- true
        depth

    // Iterative, so a deeply nested document cannot overflow the stack here
    let private getSelectionSetShape (root : Selection list) =
        let mutable selections = 0L
        let mutable depth = 0
        let spreads = ResizeArray<struct (string * int)> ()
        let pending = Stack<struct (Selection list * int)> ()
        pending.Push (struct (root, 1))
        while pending.Count > 0 do
            let struct (selectionSet, level) = pending.Pop ()
            if not selectionSet.IsEmpty && level > depth then
                depth <- level
            for selection in selectionSet do
                selections <- selections + 1L
                // The directives of a selection are validated with their arguments wherever a spread brings it, so both count
                // along with it. The arguments of a field do not: a valid field has no more of them than the schema defines
                for directive in selection.Directives do
                    selections <- selections + 1L + int64 directive.Arguments.Length
                depth <- max depth (level + directivesDepth selection.Directives)
                match selection with
                | Field field ->
                    depth <- max depth (level + argumentsDepth field.Arguments)
                    if not field.SelectionSet.IsEmpty then
                        pending.Push (struct (field.SelectionSet, level + 1))
                | InlineFragment fragment -> pending.Push (struct (fragment.SelectionSet, level + 1))
                | FragmentSpread spread -> spreads.Add (struct (spread.Name, level))
        { Selections = selections; Depth = depth; Spreads = spreads }

    let private getFragmentShapes (fragments : Dictionary<string, FragmentDefinition>) =
        let shapes = Dictionary<string, SelectionSetShape> (fragments.Count, StringComparer.Ordinal)
        for KeyValue (name, fragment) in fragments do
            shapes.Add (name, getSelectionSetShape fragment.SelectionSet)
        shapes

    /// <summary>
    /// The names of the fragments that are part of a fragment spread cycle, including fragments that spread themselves.
    /// </summary>
    /// <remarks>
    /// Iterative Tarjan's strongly connected components algorithm, linear in the number of fragment spreads.
    /// </remarks>
    let private findCyclicFragments (shapes : Dictionary<string, SelectionSetShape>) =
        let indexes = Dictionary<string, int> (shapes.Count, StringComparer.Ordinal)
        let lowLinks = Dictionary<string, int> (shapes.Count, StringComparer.Ordinal)
        let onStack = HashSet<string> (StringComparer.Ordinal)
        let componentStack = Stack<string> ()
        let cyclic = HashSet<string> (StringComparer.Ordinal)
        // Each entry is a fragment and the position of the next of its spreads to follow
        let pending = Stack<struct (string * int)> ()
        let visit (name : string) =
            let index = indexes.Count
            indexes.Add (name, index)
            lowLinks.Add (name, index)
            componentStack.Push name
            onStack.Add name |> ignore
            pending.Push (struct (name, 0))
        for root in shapes.Keys do
            if not (indexes.ContainsKey root) then
                visit root
                while pending.Count > 0 do
                    let struct (name, position) = pending.Pop ()
                    let spreads = shapes[name].Spreads
                    if position < spreads.Count then
                        pending.Push (struct (name, position + 1))
                        let struct (target, _) = spreads[position]
                        if String.Equals (target, name, StringComparison.Ordinal) then
                            // A fragment that spreads itself is a cycle without any other fragment
                            cyclic.Add name |> ignore
                        elif onStack.Contains target then
                            lowLinks[name] <- min (lowLinks[name]) (indexes[target])
                        elif shapes.ContainsKey target && not (indexes.ContainsKey target) then
                            visit target
                    else
                        if pending.Count > 0 then
                            let struct (parent, _) = pending.Peek ()
                            lowLinks[parent] <- min (lowLinks[parent]) (lowLinks[name])
                        if lowLinks[name] = indexes[name] then
                            // The fragment is the root of a strongly connected component, which is on top of the stack. The
                            // component is a cycle when it has other fragments too
                            let isCycle = not (String.Equals (componentStack.Peek (), name, StringComparison.Ordinal))
                            let mutable isRoot = false
                            while not isRoot do
                                let componentName = componentStack.Pop ()
                                onStack.Remove componentName |> ignore
                                if isCycle then
                                    cyclic.Add componentName |> ignore
                                isRoot <- String.Equals (componentName, name, StringComparison.Ordinal)
        cyclic

    /// <summary>
    /// The named fragments whose spreads are inlined while the document is validated, by name: all of them except the ones that
    /// form a cycle.
    /// </summary>
    /// <remarks>
    /// Following the spreads of a cycle inlines every simple path through it, which grows factorially with the size of the cycle.
    /// The cycles themselves are reported by <see cref="validateFragmentsMustNotFormCycles"/>.
    /// </remarks>
    let private getInlinableFragments (fragmentDefinitions : FragmentDefinition list) =
        let fragments = getFragmentsByName fragmentDefinitions
        for name in fragments |> getFragmentShapes |> findCyclicFragments do
            fragments.Remove name |> ignore
        fragments

    /// Adds two counts, stopping at the cap instead of overflowing
    let private addSaturated (cap : int64) (total : int64) (count : int64) =
        if count >= cap - total then cap else total + count

    /// <summary>
    /// The number of selections, counting their directives and the arguments of those, and the nesting depth that validating
    /// the document inlines, the number saturated at <paramref name="selectionCap"/>.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Every operation and fragment definition is counted with its fragment spreads inlined, as
    /// <see cref="getValidationContext"/> builds them. Spreads of fragments that form a cycle are not inlined, but some rules
    /// follow them for each operation, visiting every fragment once, so an operation that reaches a cycle also counts all the
    /// fragments of the document once.
    /// </para>
    /// <para>
    /// The count of each fragment is computed once (as in Apollo Server's <c>RecursiveSelectionsLimit</c> rule),
    /// and the traversal is iterative, so neither an exponential fragment bomb nor a long chain of fragments can stall
    /// or overflow it.
    /// </para>
    /// </remarks>
    let internal measureDocument (selectionCap : int64) (ast : Document) : struct (int64 * int) =
        let fragments = getFragmentDefinitions ast |> getFragmentsByName
        let shapes = getFragmentShapes fragments
        let cyclic = findCyclicFragments shapes
        let allFragmentSelections =
            (0L, shapes.Values)
            ||> Seq.fold (fun total shape -> addSaturated selectionCap total shape.Selections)
        let isInlined name = shapes.ContainsKey name && not (cyclic.Contains name)
        let inlined = Dictionary<string, struct (int64 * int * bool)> (shapes.Count, StringComparer.Ordinal)
        // Requires the inlined size of every inlined spread target to be known already
        let inlineSpreads (shape : SelectionSetShape) =
            let mutable selections = shape.Selections
            let mutable depth = shape.Depth
            let mutable reachesCycle = false
            for spread in shape.Spreads do
                let struct (target, level) = spread
                if isInlined target then
                    let struct (targetSelections, targetDepth, targetReachesCycle) = inlined[target]
                    selections <- addSaturated selectionCap selections targetSelections
                    depth <- max depth (level + targetDepth)
                    reachesCycle <- reachesCycle || targetReachesCycle
                else
                    reachesCycle <- reachesCycle || cyclic.Contains target
            struct (selections, depth, reachesCycle)
        // The fragments that are still to be inlined, each above those that spread it
        let pending = Stack<string> ()
        let pushMissingTargets (shape : SelectionSetShape) =
            let mutable pushed = false
            for spread in shape.Spreads do
                let struct (target, _) = spread
                if isInlined target && not (inlined.ContainsKey target) then
                    pending.Push target
                    pushed <- true
            pushed
        let measure (shape : SelectionSetShape) =
            // Post-order over the spread targets, which form no cycle, so this terminates
            pushMissingTargets shape |> ignore
            while pending.Count > 0 do
                let name = pending.Peek ()
                if inlined.ContainsKey name then
                    pending.Pop () |> ignore
                else
                    let nameShape = shapes[name]
                    if not (pushMissingTargets nameShape) then
                        pending.Pop () |> ignore
                        inlined.Add (name, inlineSpreads nameShape)
            inlineSpreads shape
        let shapeOf (definition : Definition) =
            match definition with
            // The shapes of the fragments are known, except of one whose name an earlier fragment has
            | FragmentDefinition fragment when
                fragment.Name.IsSome
                && LanguagePrimitives.PhysicalEquality fragments[fragment.Name.Value] fragment
                ->
                shapes[fragment.Name.Value]
            | _ -> getSelectionSetShape definition.SelectionSet
        let mutable selections = 0L
        let mutable depth = 0
        for definition in ast.Definitions do
            let struct (definitionSelections, definitionDepth, reachesCycle) = measure (shapeOf definition)
            selections <- addSaturated selectionCap selections definitionSelections
            depth <- max depth definitionDepth
            // Validation follows everything that can nest by recursion, not only the selections
            depth <- max depth (directivesDepth definition.Directives)
            match definition with
            | OperationDefinition operation ->
                if reachesCycle then
                    selections <- addSaturated selectionCap selections allFragmentSelections
                for variable in operation.VariableDefinitions do
                    depth <- max depth (typeDepth variable.Type)
                    match variable.DefaultValue with
                    | Some defaultValue -> depth <- max depth (valueDepth defaultValue)
                    | None -> ()
            | _ -> ()
        struct (selections, depth)

    /// <summary>
    /// Rejects a document whose validation would inline more selections or nest deeper than allowed,
    /// before any validation context is built for it.
    /// </summary>
    /// <remarks>
    /// Validating and planning a document follow it by recursion, so a deeply nested one that fails this check would overflow
    /// the stack, which terminates the process. The check itself never recurses.
    /// </remarks>
    let internal checkDocumentLimits (maxRecursiveSelections : int) (maxNestingDepth : int) (ast : Document) =
        let struct (selections, depth) = measureDocument (int64 maxRecursiveSelections + 1L) ast
        if selections > int64 maxRecursiveSelections then
            AstError.AsResult $"The document recursively requests too many selections (more than %i{maxRecursiveSelections})."
        elif depth > maxNestingDepth then
            AstError.AsResult $"The document is nested too deeply once fragment spreads are inlined (more than %i{maxNestingDepth} levels)."
        else
            Success

    /// Prepare a ValidationContext for the given Document and SchemaInfo to make validation operations easier.
    let internal getValidationContext (schemaInfo : SchemaInfo) (ast : Document) =
        let fragmentDefinitions = getFragmentDefinitions ast
        let inlinableFragments = getInlinableFragments fragmentDefinitions
        let fragmentInfos =
            fragmentDefinitions
            |> List.vchoose (fun def -> voption {
                let! typeCondition = def.TypeCondition
                let! fragType = schemaInfo.TryGetTypeByName typeCondition
                let fragCtx = {
                    Schema = schemaInfo
                    Fragments = inlinableFragments
                    ParentType = fragType
                    FragmentType = ValueSome (Spread (def.Name.Value, def.Directives, fragType))
                    Path = [ def.Name.Value ]
                    SelectionSet = def.SelectionSet
                }
                return FragmentDefinitionInfo { Definition = def; SelectionSet = getSelectionSetInfo [] fragCtx }
            })
        let operationInfos =
            getOperationDefinitions ast
            |> List.vchoose (fun def -> voption {
                let! parentType = schemaInfo.TryGetOperationType def.OperationType
                let path = def.Name |> ValueOption.map box |> ValueOption.toList
                let opCtx = {
                    Schema = schemaInfo
                    Fragments = inlinableFragments
                    ParentType = parentType
                    FragmentType = ValueNone
                    Path = path
                    SelectionSet = def.SelectionSet
                }
                return OperationDefinitionInfo { Definition = def; SelectionSet = getSelectionSetInfo [] opCtx }
            })
        {
            Definitions = fragmentInfos @ operationInfos
            Schema = schemaInfo
            Document = ast
            InlinableFragments = inlinableFragments
        }

    /// Reports, in the order of their first definition, the operation names defined more than once.
    let internal validateOperationNameUniqueness (ctx : ValidationContext) =
        // Counted in one pass: counting every name against all definitions is quadratic in the number of operations
        let counts = Dictionary<string, int> (StringComparer.Ordinal)
        let names = ResizeArray<string> ()
        for definition in ctx.Document.Definitions do
            match definition with
            | OperationDefinition { Name = ValueSome name } ->
                match counts.TryGetValue name with
                | true, count -> counts[name] <- count + 1
                | false, _ ->
                    counts.Add (name, 1)
                    names.Add name
            | _ -> ()
        names
        |> ValidationResult.collect (fun name ->
            let count = counts[name]
            if count <= 1 then
                Success
            else
                AstError.AsResult $"Operation '%s{name}' has %i{count} definitions. Each operation name must be unique."
        )

    let internal validateLoneAnonymousOperation (ctx : ValidationContext) =
        let operations = ctx.OperationDefinitions |> List.map _.Definition
        let unamed = operations |> List.filter _.Name.IsNone
        if unamed.Length = 0 then
            Success
        elif unamed.Length = 1 && operations.Length = 1 then
            Success
        else
            AstError.AsResult
                "An anonymous operation must be the only operation in a document. This document has at least one anonymous operation and more than one operation."

    let internal validateSubscriptionSingleRootField (ctx : ValidationContext) =
        // Only a subscription needs them. Unlike the fragments that are inlined, they include those of a cycle, which the walk
        // below follows once
        let fragments = lazy (getFragmentDefinitions ctx.Document |> getFragmentsByName)
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def when def.OperationType = Subscription ->
                // As in CollectFields, each fragment is collected once per operation, those that form a cycle included,
                // and fields are grouped by response name.
                // The selections are walked depth first with a stack: following the spreads by recursion would nest once
                // for every fragment of a chain
                let visitedFragments = HashSet<string> (StringComparer.Ordinal)
                let responseNames = HashSet<string> (StringComparer.Ordinal)
                let namesInWalkOrder = ResizeArray<string> ()
                let pending = Stack<Selection list> ()
                pending.Push def.SelectionSet
                while pending.Count > 0 do
                    match pending.Pop () with
                    | [] -> ()
                    | selection :: rest ->
                        pending.Push rest
                        match selection with
                        | Field field when responseNames.Add field.AliasOrName -> namesInWalkOrder.Add field.AliasOrName
                        | Field _ -> ()
                        | InlineFragment frag -> pending.Push frag.SelectionSet
                        | FragmentSpread spread when visitedFragments.Add spread.Name ->
                            match fragments.Value.TryGetValue spread.Name with
                            | true, frag -> pending.Push frag.SelectionSet
                            | false, _ -> ()
                        | FragmentSpread _ -> ()
                if namesInWalkOrder.Count <= 1 then
                    Success
                else
                    // The message lists the names last found first
                    let fieldNames = String.Join (", ", Seq.rev namesInWalkOrder)
                    match def.Name with
                    | ValueSome operationName ->
                        AstError.AsResult
                            $"Subscription operations should have only one root field. Operation '%s{operationName}' has %i{namesInWalkOrder.Count} fields (%s{fieldNames})."
                    | ValueNone ->
                        AstError.AsResult
                            $"Subscription operations should have only one root field. Operation has %i{namesInWalkOrder.Count} fields (%s{fieldNames})."
            | _ -> Success)

    let internal validateSelectionFieldTypes (ctx : ValidationContext) =
        onAllSelections ctx (fun selection ->
            if metaTypeFields.ContainsKey (selection.Field.Name) then
                Success
            else
                let exists =
                    selection.FragmentOrParentType.Fields
                    |> ValueOption.map (Array.exists (fun f -> f.Name = selection.Field.Name))
                    |> ValueOption.defaultValue false
                if not exists then
                    AstError.AsResult (
                        $"Field '%s{selection.Field.Name}' is not defined in schema type '%s{selection.FragmentOrParentType.Name}'.",
                        selection.Path
                    )
                else
                    Success)

    /// <summary>
    /// The object types of the selection sets that hold a field and the fields it is selected under, with none for a
    /// selection set of an interface or a union.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Two fields have to have the same name and arguments only when no level of their paths names two different object
    /// types: fields of different object types are never part of the same object of a response.
    /// </para>
    /// <para>
    /// A path has a single instance, so that fields selected under the same object types are compared once.
    /// </para>
    /// </remarks>
    [<Sealed>]
    type private ObjectTypePath
        /// <param name="parent">The path of the field whose selection set holds the field of this path.</param>
        /// <param name="objectType">The object type of that selection set, none for an interface or a union.</param>
        (parent : ObjectTypePath voption, objectType : string voption) =

        let length =
            match parent with
            | ValueSome (parent : ObjectTypePath) -> parent.Length + 1
            | ValueNone -> 1

        member _.Parent = parent
        member _.ObjectType = objectType

        /// The number of levels of the path
        member _.Length : int = length

        /// The object types of all the levels, the outermost one first
        member this.ToArray () : string voption[] =
            let objectTypes = Array.zeroCreate length
            let mutable level = ValueSome this
            while level.IsSome do
                objectTypes[level.Value.Length - 1] <- level.Value.ObjectType
                level <- level.Value.Parent
            objectTypes

    /// <summary>
    /// A field selected under a response name, as <see cref="EarlierFields"/> keeps it.
    /// </summary>
    type private IndexedField = {
        /// The field.
        Field : SelectionInfo
        /// A number that fields with the same name and arguments share.
        Signature : int
        /// The position of the field among the fields it was added after, so that an earlier field has a lower one.
        Order : int
    }

    /// <summary>
    /// A node of <see cref="EarlierFields"/>: the fields whose paths lead to it through the same object types, outermost
    /// level first.
    /// </summary>
    /// <remarks>
    /// A node knows the first field below it and the first one below it with another signature than the first one, which
    /// is enough to tell the first field below it with a signature that is not a given one.
    /// </remarks>
    [<Sealed>]
    type private PathNode () =
        let mutable first : IndexedField voption = ValueNone
        let mutable firstWithOtherSignature : IndexedField voption = ValueNone
        let mutable objectChildren : Dictionary<string, PathNode> voption = ValueNone
        let mutable abstractChild : PathNode voption = ValueNone

        /// Remembers a field added below the node
        member _.Record (field : IndexedField) =
            match first with
            | ValueNone -> first <- ValueSome field
            | ValueSome first when firstWithOtherSignature.IsNone && first.Signature <> field.Signature ->
                firstWithOtherSignature <- ValueSome field
            | ValueSome _ -> ()

        /// The first field added below the node whose signature is not the given one
        member _.FirstWithOtherSignature (signature : int) =
            match first with
            | ValueSome first when first.Signature <> signature -> ValueSome first
            | ValueSome _ -> firstWithOtherSignature
            | ValueNone -> ValueNone

        /// The node of the fields whose next level is the object type, or an interface or a union when there is none
        member _.GetOrAddChild (objectType : string voption) =
            match objectType with
            | ValueSome objectType ->
                let children =
                    match objectChildren with
                    | ValueSome children -> children
                    | ValueNone ->
                        let children = Dictionary<string, PathNode> (StringComparer.Ordinal)
                        objectChildren <- ValueSome children
                        children
                match children.TryGetValue objectType with
                | true, child -> child
                | false, _ ->
                    let child = PathNode ()
                    children.Add (objectType, child)
                    child
            | ValueNone ->
                match abstractChild with
                | ValueSome child -> child
                | ValueNone ->
                    let child = PathNode ()
                    abstractChild <- ValueSome child
                    child

        /// <summary>
        /// The first field below the node whose path can be of the same object of a response as the rest of the path, and
        /// whose signature is not the given one, unless <paramref name="best"/> is an earlier field.
        /// </summary>
        /// <param name="path">The object types of the path, see <see cref="ObjectTypePath.ToArray"/>.</param>
        /// <param name="level">The position in the path of the first level that is left.</param>
        /// <param name="signature">The signature that the field must not have.</param>
        /// <param name="best">The earliest field found so far.</param>
        member this.FindConflict (path : string voption[], level : int, signature : int, best : IndexedField voption) =
            match this.FirstWithOtherSignature signature with
            | ValueNone -> best
            // Nothing below the node comes before the best field found
            | ValueSome earliest when best.IsSome && earliest.Order >= best.Value.Order -> best
            | ValueSome earliest when level = path.Length -> ValueSome earliest
            | ValueSome _ ->
                let mutable best = best
                // Fields of different object types are never of the same object, whereas an interface or a union
                // allows every object type
                match objectChildren, path[level] with
                | ValueSome children, ValueSome objectType ->
                    match children.TryGetValue objectType with
                    | true, child -> best <- child.FindConflict (path, level + 1, signature, best)
                    | false, _ -> ()
                | ValueSome children, ValueNone ->
                    for child in children.Values do
                        best <- child.FindConflict (path, level + 1, signature, best)
                | ValueNone, _ -> ()
                match abstractChild with
                | ValueSome child -> best <- child.FindConflict (path, level + 1, signature, best)
                | ValueNone -> ()
                best

    /// <summary>
    /// The fields of one response name found so far, indexed by the object types of their paths, so that a field is
    /// compared only with the earlier fields whose paths allow it to be of the same object of a response.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Two fields can be of the same object of a response unless a level of their paths names two different object types:
    /// the index is a trie over those levels, with a node for the fields selected under an interface or a union at a level,
    /// which can be of any object type.
    /// </para>
    /// <para>
    /// Comparing a field with every earlier field instead takes time quadratic in the number of fields, even when the
    /// fields with other arguments are selected under different object types, and so cannot conflict.
    /// </para>
    /// <para>
    /// The index does not make every document linear: a field selected under an interface or a union at a level can be of
    /// the same object as the fields under any object type of that level, so finding its conflict visits all their nodes
    /// that hold a field with another signature. The levels are counted from the root of the operation, so a node stands for
    /// at least one selection of the document, and a lookup visits no more nodes than the document has selections. Counted
    /// from the innermost level, every field would have nodes of its own for all the levels above it. The selections that a
    /// document may have, see <see cref="DocumentLimitsDefaults.MaxRecursiveSelections"/>, thus bound the visits of all the
    /// lookups to a fraction of a second.
    /// </para>
    /// </remarks>
    [<Sealed>]
    type private EarlierFields () =
        let root = PathNode ()
        let mutable count = 0

        /// Adds the field with the object types of its path after those added so far
        member _.Add (field : SelectionInfo, path : string voption[], signature : int) =
            let indexed = { Field = field; Signature = signature; Order = count }
            count <- count + 1
            let mutable node = root
            node.Record indexed
            for objectType in path do
                node <- node.GetOrAddChild objectType
                node.Record indexed

        /// The earliest field added that can be of the same object as the field and has another signature
        member _.FindConflict (path : string voption[], signature : int) =
            root.FindConflict (path, 0, signature, ValueNone)

    /// Orders the names and arguments of fields. The structural comparer of F# boxes both struct tuples for every comparison.
    let private signatureComparer =
        Comparer<struct (string * Argument list)>.Create (fun struct (name, arguments) struct (otherName, otherArguments) ->
            match String.CompareOrdinal (name, otherName) with
            | 0 -> compare arguments otherArguments
            | order -> order
        )

    /// <summary>
    /// The state of the field selection merging rule for one document.
    /// </summary>
    /// <remarks>
    /// The rule stops once it has found more errors than validation reports.
    /// </remarks>
    type private FieldMergingState
        /// <param name="maxErrors">The number of errors validation reports; the rule stops once it has found more.</param>
        (maxErrors : int) =

        let paths = Dictionary<struct (ObjectTypePath voption * string voption), ObjectTypePath> ()
        // The structural hash of F# forgets the first items of a long list, so thousands of lists can be made to share a hash
        // code: the names and arguments of fields are numbered through a sorted dictionary instead, once for every field of
        // the document however often it is inlined
        let signatures = SortedDictionary<struct (string * Argument list), int> (signatureComparer)
        let fieldSignatures = Dictionary<Field, int> (HashIdentity.Reference)

        member val ErrorCount = 0 with get, set
        member this.IsOverBudget = this.ErrorCount > maxErrors
        member this.Report (message : string, path : FieldPath) =
            this.ErrorCount <- this.ErrorCount + 1
            AstError.AsResult (message, path)

        /// <summary>
        /// The items, up to the one after which the rule is over the budget: the items after it are not enumerated.
        /// </summary>
        /// <remarks>
        /// <see cref="ValidationResult.collect"/> counts the errors of the items it is given only, whereas the budget is
        /// that of the rule: the groups of fields that precede a group may have used it up, or nearly.
        /// </remarks>
        member this.WithinBudget (items : 'T seq) = items |> Seq.takeWhile (fun _ -> not this.IsOverBudget)

        /// The path of a field selected under the field with the parent path
        member _.PathOf (parent : ObjectTypePath voption, selection : SelectionInfo) =
            let parentType = selection.FragmentOrParentType
            let objectType =
                if parentType.Kind = TypeKind.OBJECT then ValueSome parentType.Name else ValueNone
            let key = struct (parent, objectType)
            match paths.TryGetValue key with
            | true, path -> path
            | false, _ ->
                let path = ObjectTypePath (parent, objectType)
                paths.Add (key, path)
                path

        /// A number that two fields share when they have the same name and arguments
        member _.SignatureOf (field : Field) =
            match fieldSignatures.TryGetValue field with
            | true, signature -> signature
            | false, _ ->
                // The order of arguments carries no meaning, so the same arguments in another order share a number. The
                // fields of an input object are in a map, which is ordered already
                let arguments =
                    field.Arguments
                    |> List.sortWith (fun first second -> String.CompareOrdinal (first.Name, second.Name))
                let key = struct (field.Name, arguments)
                let signature =
                    match signatures.TryGetValue key with
                    | true, signature -> signature
                    | false, _ ->
                        let signature = signatures.Count
                        signatures.Add (key, signature)
                        signature
                fieldSignatures.Add (field, signature)
                signature

    /// <summary>
    /// Reports the fields, all with one response name, that can be of the same object as an earlier one but select another
    /// field or other arguments.
    /// </summary>
    /// <remarks>
    /// Fields with the same name and arguments under the same object types are interchangeable here, so each such kind of
    /// field is compared once with the earlier kinds, and reported once. Comparing every pair of fields instead grows
    /// quadratically with the number of times a field is selected, and so does comparing a kind with every earlier kind,
    /// so the earlier kinds are indexed by their paths, see <see cref="EarlierFields"/>.
    /// </remarks>
    let private fieldsMustBeIdentical (state : FieldMergingState) (fields : struct (SelectionInfo * ObjectTypePath)[]) =
        let signatureOf struct (field : SelectionInfo, _ : ObjectTypePath) = state.SignatureOf field.Field
        let haveOneSignature () =
            let first = signatureOf fields[0]
            fields |> Array.forall (fun field -> signatureOf field = first)
        // The signatures are found only up to the first one that differs, and after it as far as the budget lets the rule
        // go: the fields of a document that already has too many errors are not numbered at all
        if state.IsOverBudget || haveOneSignature () then
            Success
        else
            let kinds = HashSet<struct (ObjectTypePath * int)> ()
            let earlier = EarlierFields ()
            fields
            |> state.WithinBudget
            |> ValidationResult.collect (fun (struct (field, path) as selected) ->
                let signature = signatureOf selected
                if not (kinds.Add (struct (path, signature))) then
                    Success
                else
                    let objectTypes = path.ToArray ()
                    let conflicting = earlier.FindConflict (objectTypes, signature)
                    earlier.Add (field, objectTypes, signature)
                    match conflicting with
                    | ValueNone -> Success
                    | ValueSome { Field = other } when String.Equals (other.Field.Name, field.Field.Name, StringComparison.Ordinal) ->
                        state.Report (
                            $"Field name or alias '%s{other.AliasOrName}' refers to field '%s{other.Field.Name}' two times, but each reference has different argument sets.",
                            other.Path
                        )
                    | ValueSome { Field = other } ->
                        state.Report (
                            $"Field name or alias '%s{other.AliasOrName}' is referring to fields '%s{other.Field.Name}' and '%s{field.Field.Name}', but they are different fields in the scope of the parent type.",
                            other.Path
                        ))

    /// The return type that stands for every object, interface and union type in the shape of a response
    let private compositeShape = {
        Kind = TypeKind.OBJECT
        Name = ValueNone
        Description = ValueNone
        OfType = ValueNone
    }

    /// <summary>
    /// What fields with one response name must share of their return types: the lists and non-null wrappers, and the type
    /// of a leaf.
    /// </summary>
    /// <remarks>
    /// Which composite type a field returns does not matter here, only what the fields select from it: fields of different
    /// object types are never of the same object, so they can return different types of the same shape.
    /// </remarks>
    let rec private responseShape (typeRef : IntrospectionTypeRef) =
        match typeRef.Kind with
        | TypeKind.NON_NULL
        | TypeKind.LIST when typeRef.OfType.IsSome -> { typeRef with OfType = ValueSome (responseShape typeRef.OfType.Value) }
        | TypeKind.OBJECT
        | TypeKind.INTERFACE
        | TypeKind.UNION -> compositeShape
        | _ -> typeRef

    /// Whether two fields return the same type. The schema has one reference for the type of each field, so most comparisons
    /// end at the reference instead of going through the type.
    let private returnSameType (first : SelectionInfo) (second : SelectionInfo) =
        match first.FieldType, second.FieldType with
        | ValueSome first, ValueSome second -> obj.ReferenceEquals (first, second) || first = second
        | ValueNone, ValueNone -> true
        | _ -> false

    /// <summary>
    /// Checks fields that share a response name, and then the fields they select, all together.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Checking them as one group covers every pair of them, and every field of the document is in one group only, so the
    /// rule does not revisit the fields however deep fields with the same response name are nested.
    /// </para>
    /// <para>
    /// The groups are checked one after another, and the errors of all of them count against the number that the rule
    /// reports: a group reports no more once its errors and those of the groups before it are more than that number, rather
    /// than as many as it would report on its own.
    /// </para>
    /// <para>
    /// The rule does not look at the fields under a field whose response name is selected once, although they can conflict
    /// with each other: documents in which they do have always been accepted, such as one that selects <c>id</c> from two
    /// types of a union when only one of them has a non-null <c>id</c>. Fields that return different composite types have
    /// always been rejected instead, so all the fields under them are checked.
    /// </para>
    /// </remarks>
    /// <param name="state">The state of the rule for the document.</param>
    /// <param name="checksSingleFields">Whether the fields under a field with a response name of its own are checked.</param>
    /// <param name="fields">The fields that share a response name.</param>
    let rec private fieldsCanMerge (state : FieldMergingState) (checksSingleFields : bool) (fields : struct (SelectionInfo * ObjectTypePath)[]) =
        let struct (first, _) = fields[0]
        if state.IsOverBudget then
            Success
        elif fields |> Array.forall (fun struct (field, _) -> returnSameType first field) then
            // Fields that return one type are of one shape, so there is nothing to group
            let identical = fieldsMustBeIdentical state fields
            if
                state.IsOverBudget
                || fields |> Array.forall (fun struct (field, _) -> field.SelectionSet.IsEmpty)
            then
                identical
            else
                identical @@ selectionSetsCanMerge state checksSingleFields fields
        else
            // Only the selections of fields of one shape are merged, so those of different shapes are checked apart
            let fieldsByShape = fields.ToLookup (fun struct (field, _) -> field.FieldType |> ValueOption.map responseShape)
            let sameShape =
                fieldsByShape
                |> Seq.skip 1
                |> state.WithinBudget
                |> ValidationResult.collect (fun _ ->
                    state.Report (
                        $"Field name or alias '%s{first.AliasOrName}' appears two times, but they do not have the same return types in the scope of the parent type.",
                        first.Path
                    ))
            let identical = fieldsMustBeIdentical state fields
            sameShape
            @@ identical
            @@ (fieldsByShape
                |> state.WithinBudget
                |> ValidationResult.collect (fun fieldsOfShape ->
                    let struct (first, _) = Seq.head fieldsOfShape
                    let returnDifferentTypes =
                        fieldsOfShape
                        |> Seq.exists (fun struct (field, _) -> not (returnSameType first field))
                    selectionSetsCanMerge state (checksSingleFields || returnDifferentTypes) fieldsOfShape
                ))

    /// Checks the fields that the fields select, all together
    and private selectionSetsCanMerge
        (state : FieldMergingState)
        (checksSingleFields : bool)
        (fields : struct (SelectionInfo * ObjectTypePath) seq)
        =
        seq {
            for struct (field, path) in fields do
                for selection in field.SelectionSet -> struct (selection, state.PathOf (ValueSome path, selection))
        }
        |> selectionsCanMerge state checksSingleFields

    /// Checks the fields of the selections that share a response name
    and private selectionsCanMerge
        (state : FieldMergingState)
        (checksSingleFields : bool)
        (selections : struct (SelectionInfo * ObjectTypePath) seq)
        =
        selections.ToLookup ((fun struct (field, _) -> field.AliasOrName), StringComparer.Ordinal)
        |> ValidationResult.collect (fun sameName ->
            // A group of a lookup knows its size, so only the fields that are compared are copied to an array
            if sameName.Count () > 1 then
                fieldsCanMerge state checksSingleFields (Seq.toArray sameName)
            elif checksSingleFields then
                // The field has nothing to be compared with, but the fields that it selects may conflict with each other
                selectionSetsCanMerge state checksSingleFields sameName
            else
                Success
        )

    /// The field selection merging rule, stopping once it has found more than the given number of errors.
    let internal validateFieldSelectionMergingWithin (maxErrors : int) (ctx : ValidationContext) =
        let state = FieldMergingState maxErrors
        ctx.Definitions
        |> ValidationResult.collect (fun def ->
            match def.SelectionSet with
            // A single selection has nothing to be merged with
            | []
            | [ _ ] -> Success
            | selectionSet ->
                selectionSet
                |> Seq.map (fun selection -> struct (selection, state.PathOf (ValueNone, selection)))
                |> selectionsCanMerge state false
        )

    let internal validateFieldSelectionMerging (ctx : ValidationContext) =
        validateFieldSelectionMergingWithin DocumentLimitsDefaults.MaxValidationErrors ctx

    let rec private checkLeafFieldSelection (selection : SelectionInfo) =
        let rec validateByKind (fieldType : IntrospectionTypeRef) (selectionSetLength : int) =
            match fieldType.Kind with
            | TypeKind.NON_NULL
            | TypeKind.LIST when fieldType.OfType.IsSome -> validateByKind fieldType.OfType.Value selectionSetLength
            | TypeKind.SCALAR
            | TypeKind.ENUM when selectionSetLength > 0 ->
                AstError.AsResult (
                    $"Field '%s{selection.Field.Name}' of '%s{selection.FragmentOrParentType.Name}' type is of type kind %s{fieldType.Kind.ToString ()}, and therefore should not contain inner fields in its selection.",
                    selection.Path
                )
            | TypeKind.INTERFACE
            | TypeKind.UNION
            | TypeKind.OBJECT when selectionSetLength = 0 ->
                AstError.AsResult (
                    $"Field '%s{selection.Field.Name}' of '%s{selection.FragmentOrParentType.Name}' type is of type kind %s{fieldType.Kind.ToString ()}, and therefore should have inner fields in its selection.",
                    selection.Path
                )
            | _ -> Success
        match selection.FieldType with
        // The selection set as it is written: the inlined one is empty for a spread of a fragment that does not exist or
        // forms a cycle, which other rules report
        | ValueSome fieldType -> validateByKind fieldType selection.Field.SelectionSet.Length
        | ValueNone -> Success

    let internal validateLeafFieldSelections (ctx : ValidationContext) = onAllSelections ctx checkLeafFieldSelection

    let private checkFieldArgumentNames (schemaInfo : SchemaInfo) (selection : SelectionInfo) =
        let argumentsValid =
            selection.Field.Arguments
            |> ValidationResult.collect (fun arg ->
                let schemaArgumentNames =
                    metaTypeFields.TryFind (selection.Field.Name)
                    |> ValueOption.ofOption
                    |> ValueOption.map _.ArgumentNames
                    |> ValueOption.defaultWith (fun () -> selection.InputValues |> Array.map _.Name)
                match schemaArgumentNames |> Array.vtryFind (fun x -> x = arg.Name) with
                | ValueSome _ -> Success
                | ValueNone ->
                    AstError.AsResult (
                        $"Field '%s{selection.Field.Name}' of type '%s{selection.FragmentOrParentType.Name}' does not have an input named '%s{arg.Name}' in its definition.",
                        selection.Path
                    ))
        let directivesValid =
            selection.Field.Directives
            |> ValidationResult.collect (fun directive ->
                match
                    schemaInfo.Directives
                    |> Array.vtryFind (fun d -> d.Name = directive.Name)
                with
                | ValueSome directiveType ->
                    directive.Arguments
                    |> ValidationResult.collect (fun arg ->
                        match
                            directiveType.Args
                            |> Array.vtryFind (fun argt -> argt.Name = arg.Name)
                        with
                        | ValueSome _ -> Success
                        | ValueNone ->
                            AstError.AsResult (
                                $"Directive '%s{directiveType.Name}' of field '%s{selection.Field.Name}' of type '%s{selection.FragmentOrParentType.Name}' does not have an argument named '%s{arg.Name}' in its definition.",
                                selection.Path
                            ))
                | ValueNone -> Success)
        argumentsValid @@ directivesValid

    let internal validateArgumentNames (ctx : ValidationContext) = onAllSelections ctx (checkFieldArgumentNames ctx.Schema)

    let rec private validateArgumentUniquenessInSelection (selection : SelectionInfo) =
        let validateArgs (fieldOrDirective : string) (path : FieldPath) (args : Argument list) =
            args
            |> List.countBy _.Name
            |> ValidationResult.collect (fun (name, length) ->
                if length > 1 then
                    AstError.AsResult (
                        $"There are %i{length} arguments with name '%s{name}' defined in %s{fieldOrDirective}. Field arguments must be unique.",
                        path
                    )
                else
                    Success)
        let argsValid =
            validateArgs $"alias or field '%s{selection.AliasOrName}'" selection.Path selection.Field.Arguments
        let directiveArgsValid =
            selection.Field.Directives
            |> ValidationResult.collect (fun directive -> validateArgs $"directive '%s{directive.Name}'" selection.Path directive.Arguments)
        argsValid @@ directiveArgsValid

    let internal validateArgumentUniqueness (ctx : ValidationContext) = onAllSelections ctx validateArgumentUniquenessInSelection

    let private checkRequiredArguments (schemaInfo : SchemaInfo) (selection : SelectionInfo) =
        let inputsValid =
            selection.InputValues
            |> ValidationResult.collect (fun argDef ->
                match argDef.Type.Kind with
                | TypeKind.NON_NULL when argDef.DefaultValue.IsNone ->
                    match
                        selection.Field.Arguments
                        |> List.vtryFind (fun arg -> arg.Name = argDef.Name)
                    with
                    | ValueSome arg when arg.Value <> NullValue -> Success
                    | _ ->
                        AstError.AsResult (
                            $"Argument '%s{argDef.Name}' of field '%s{selection.Field.Name}' of type '%s{selection.FragmentOrParentType.Name}' is required and does not have a default value.",
                            selection.Path
                        )
                | _ -> Success)
        let directivesValid =
            selection.Field.Directives
            |> ValidationResult.collect (fun directive ->
                match
                    schemaInfo.Directives
                    |> Array.vtryFind (fun d -> d.Name = directive.Name)
                with
                | ValueSome directiveType ->
                    directiveType.Args
                    |> ValidationResult.collect (fun argDef ->
                        match argDef.Type.Kind with
                        | TypeKind.NON_NULL when argDef.DefaultValue.IsNone ->
                            match
                                directive.Arguments
                                |> List.vtryFind (fun arg -> arg.Name = argDef.Name)
                            with
                            | ValueSome arg when arg.Value <> NullValue -> Success
                            | _ ->
                                AstError.AsResult (
                                    $"Argument '%s{argDef.Name}' of directive '%s{directiveType.Name}' of field '%s{selection.Field.Name}' of type '%s{selection.FragmentOrParentType.Name}' is required and does not have a default value.",
                                    selection.Path
                                )
                        | _ -> Success)
                | ValueNone -> Success)
        inputsValid @@ directivesValid

    let internal validateRequiredArguments (ctx : ValidationContext) = onAllSelections ctx (checkRequiredArguments ctx.Schema)

    let internal validateFragmentNameUniqueness (ctx : ValidationContext) =
        let counts = Dictionary<string, int> ()
        ctx.FragmentDefinitions
        |> List.iter (fun frag ->
            frag.Definition.Name
            |> ValueOption.iter (fun name -> Dictionary.addWith (+) name 1 counts))
        counts
        |> ValidationResult.collect (fun (KeyValue (name, length)) ->
            if length > 1 then
                AstError.AsResult
                    $"There are %i{length} fragments with name '%s{name}' in the document. Fragment definitions must have unique names."
            else
                Success)

    let rec private checkFragmentTypeExistence
        (fragmentDefinitions : FragmentDefinition list)
        (schemaInfo : SchemaInfo)
        (path : FieldPath)
        (frag : FragmentDefinition)
        =
        let typeConditionsValid =
            match frag.TypeCondition with
            // An inline fragment without a type condition applies to its parent type
            | ValueNone -> Success
            | ValueSome typeCondition ->
                match schemaInfo.TryGetTypeByName typeCondition with
                | Some _ -> Success
                | None ->
                    match frag.Name with
                    | ValueSome name ->
                        AstError.AsResult
                            $"Fragment '%s{name}' has type condition '%s{typeCondition}', but that type does not exist in the schema."
                    | ValueNone ->
                        AstError.AsResult (
                            $"Inline fragment has type condition '%s{typeCondition}', but that type does not exist in the schema.",
                            path
                        )
        typeConditionsValid
        @@ (frag.SelectionSet
            |> ValidationResult.collect (checkFragmentTypeExistenceInSelection fragmentDefinitions schemaInfo path))

    and private checkFragmentTypeExistenceInSelection (fragmentDefinitions : FragmentDefinition list) (schemaInfo : SchemaInfo) (path : FieldPath) =
        function
        | Field field ->
            let path = box field.AliasOrName :: path
            field.SelectionSet
            |> ValidationResult.collect (checkFragmentTypeExistenceInSelection fragmentDefinitions schemaInfo path)
        | InlineFragment frag -> checkFragmentTypeExistence fragmentDefinitions schemaInfo path frag
        | _ -> Success

    let internal validateFragmentTypeExistence (ctx : ValidationContext) =
        let fragmentDefinitions = getFragmentDefinitions ctx.Document
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | FragmentDefinition frag ->
                let path = frag.Name |> ValueOption.map box |> ValueOption.toList
                checkFragmentTypeExistence fragmentDefinitions ctx.Schema path frag
            | OperationDefinition odef ->
                let path = odef.Name |> ValueOption.map box |> ValueOption.toList
                odef.SelectionSet
                |> ValidationResult.collect (checkFragmentTypeExistenceInSelection fragmentDefinitions ctx.Schema path))

    let private checkFragmentOnCompositeType (selection : SelectionInfo) =
        match selection.FragmentType with
        | ValueSome fragType ->
            match fragType.Kind with
            | TypeKind.UNION
            | TypeKind.OBJECT
            | TypeKind.INTERFACE -> Success
            | _ when selection.FragmentSpreadName.IsSome ->
                AstError.AsResult (
                    $"Fragment '%s{selection.FragmentSpreadName.Value}' has type kind %s{fragType.Kind.ToString ()}, but fragments can only be defined in UNION, OBJECT or INTERFACE types.",
                    selection.Path
                )
            | _ ->
                AstError.AsResult (
                    $"Inline fragment has type kind %s{fragType.Kind.ToString ()}, but fragments can only be defined in UNION, OBJECT or INTERFACE types.",
                    selection.Path
                )
        | ValueNone -> Success

    let internal validateFragmentsOnCompositeTypes (ctx : ValidationContext) = onEverySelection ctx checkFragmentOnCompositeType

    let internal validateFragmentsMustBeUsed (ctx : ValidationContext) =
        let rec getSpreadNames (acc : Set<string>) =
            function
            | Field field ->
                field.SelectionSet
                |> Set.ofList
                |> Set.collect (getSpreadNames acc)
            | InlineFragment frag ->
                frag.SelectionSet
                |> Set.ofList
                |> Set.collect (getSpreadNames acc)
            | FragmentSpread spread -> acc.Add spread.Name
        let fragmentSpreadNames =
            Set.ofList ctx.Document.Definitions
            |> Set.collect (fun def ->
                Set.ofList def.SelectionSet
                |> Set.collect (getSpreadNames Set.empty))
        getFragmentDefinitions ctx.Document
        |> ValidationResult.collect (fun def ->
            if
                def.Name.IsSome
                && Set.contains def.Name.Value fragmentSpreadNames
            then
                Success
            else
                AstError.AsResult
                    $"Fragment '%s{def.Name.Value}' is not used in any operation in the document. Fragments must be used in at least one operation.")

    let rec private fragmentSpreadTargetDefinedInSelection (fragmentDefinitionNames : HashSet<string>) (path : FieldPath) =
        function
        | Field field ->
            let path = box field.AliasOrName :: path
            field.SelectionSet
            |> ValidationResult.collect (fragmentSpreadTargetDefinedInSelection fragmentDefinitionNames path)
        | InlineFragment frag ->
            frag.SelectionSet
            |> ValidationResult.collect (fragmentSpreadTargetDefinedInSelection fragmentDefinitionNames path)
        | FragmentSpread spread ->
            if fragmentDefinitionNames.Contains spread.Name then
                Success
            else
                AstError.AsResult ($"Fragment spread '%s{spread.Name}' refers to a non-existent fragment definition in the document.", path)

    let internal validateFragmentSpreadTargetDefined (ctx : ValidationContext) =
        let fragmentDefinitionNames =
            HashSet<string> (
                ctx.Definitions
                |> Seq.vchoose (function
                    | FragmentDefinitionInfo fragment -> fragment.Name
                    | OperationDefinitionInfo _ -> ValueNone),
                StringComparer.Ordinal
            )
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | FragmentDefinition frag ->
                let path = frag.Name |> ValueOption.map box |> ValueOption.toList
                frag.SelectionSet
                |> ValidationResult.collect (fragmentSpreadTargetDefinedInSelection fragmentDefinitionNames path)
            | OperationDefinition odef ->
                let path = odef.Name |> ValueOption.map box |> ValueOption.toList
                odef.SelectionSet
                |> ValidationResult.collect (fragmentSpreadTargetDefinedInSelection fragmentDefinitionNames path))

    /// Reports, in definition order, every fragment that is part of a fragment spread cycle, including fragments that spread themselves.
    let internal validateFragmentsMustNotFormCycles (ctx : ValidationContext) =
        let reported = HashSet<string> (StringComparer.Ordinal)
        getFragmentDefinitions ctx.Document
        |> ValidationResult.collect (fun fragment ->
            let name = fragment.Name.Value
            // All the fragments are inlined, except those that are part of a cycle
            if not (ctx.InlinableFragments.ContainsKey name) && reported.Add name then
                AstError.AsResult $"Fragment '%s{name}' is making a cyclic reference."
            else
                Success
        )

    /// <summary>
    /// The names of the types that an object of a type can be taken for: the type itself and its possible types.
    /// </summary>
    /// <remarks>
    /// An interface may have thousands of possible types, so they are listed once for every type of the schema, and compared
    /// once with those of another type, instead of for every fragment.
    /// </remarks>
    [<Sealed>]
    type private PossibleTypeNames () =
        let namesByType = Dictionary<string, HashSet<string>> (StringComparer.Ordinal)
        let overlaps = Dictionary<struct (string * string), bool> ()

        let namesOf (introspectionType : IntrospectionType) =
            match namesByType.TryGetValue introspectionType.Name with
            | true, names -> names
            | false, _ ->
                let names = HashSet<string> (StringComparer.Ordinal)
                names.Add introspectionType.Name |> ignore
                for possibleType in introspectionType.PossibleTypes |> ValueOption.defaultValue [||] do
                    possibleType.Name
                    |> ValueOption.iter (names.Add >> ignore)
                namesByType.Add (introspectionType.Name, names)
                names

        /// Whether an object can be of both types
        member _.Overlap (first : IntrospectionType, second : IntrospectionType) =
            // Two types overlap in either order, so a pair has one entry
            let pair =
                if String.CompareOrdinal (first.Name, second.Name) <= 0 then
                    struct (first.Name, second.Name)
                else
                    struct (second.Name, first.Name)
            match overlaps.TryGetValue pair with
            | true, overlap -> overlap
            | false, _ ->
                let first = namesOf first
                let second = namesOf second
                // The set given to Overlaps is gone through, so it is the smaller one
                let overlap =
                    if first.Count < second.Count then
                        second.Overlaps first
                    else
                        first.Overlaps second
                overlaps.Add (pair, overlap)
                overlap

    let private checkFragmentSpreadIsPossibleInSelection
        (possibleTypes : PossibleTypeNames)
        (path : FieldPath, parentType : IntrospectionType, fragmentType : IntrospectionType)
        =
        if not (possibleTypes.Overlap (parentType, fragmentType)) then
            AstError.AsResult (
                $"Fragment type condition '%s{fragmentType.Name}' is not applicable to the parent type of the field '%s{parentType.Name}'.",
                path
            )
        else
            Success

    let rec private getFragmentAndParentTypes (set : SelectionInfo list) =
        ([], set)
        ||> List.fold (fun acc selection ->
            match selection.FragmentType with
            | ValueSome fragType when fragType.Name <> selection.ParentType.Name -> (selection.Path, selection.ParentType, fragType) :: acc
            | _ -> acc)

    let internal validateFragmentSpreadIsPossible (ctx : ValidationContext) =
        let possibleTypes = PossibleTypeNames ()
        ctx.Definitions
        |> ValidationResult.collect (fun def ->
            def.SelectionSet
            |> getFragmentAndParentTypes
            |> ValidationResult.collect (checkFragmentSpreadIsPossibleInSelection possibleTypes)
        )

    /// The scalar types a string literal cannot be coerced to
    let private nonStringScalars = [| "Int"; "Float"; "Boolean" |]

    /// Compares the value of an argument by reference, so that it is looked up without being walked, and its type structurally.
    let private valueTypeComparer =
        { new IEqualityComparer<struct (InputValue * IntrospectionTypeRef)> with
            member _.Equals (x, y) =
                let struct (xValue, xType) = x
                let struct (yValue, yType) = y
                obj.ReferenceEquals (xValue, yValue) && xType = yType
            member _.GetHashCode key =
                let struct (value, typeRef) = key
                (LanguagePrimitives.PhysicalHash value * 397) ^^^ typeRef.GetHashCode ()
        }

    /// The variables of a value that uses none, shared by all such values: a set is not changed after its value is walked
    let private noVariables = HashSet<string> (StringComparer.Ordinal)

    /// What is wrong with a part of a value that is coerced to a type
    [<RequireQualifiedAccess; Struct>]
    type private DiagnosticKind =
        /// The part is null, but its type does not allow null
        | NullForNonNull
        /// The part does not match a valid literal representation for its type
        | NotCoercible
        /// An input object lacks a field that its type requires
        | MissingField
        /// An input object has a field that its type does not have
        | UnknownField
        /// The part is a variable, whose default value must be coerced to the type of the part as well
        | VariableUse

    /// <summary>
    /// What is wrong with a part of a value, or a use of a variable in it, found without the selection or the operation
    /// that the value is used in.
    /// </summary>
    [<Struct; NoComparison; NoEquality>]
    type private Diagnostic = {
        Kind : DiagnosticKind
        /// <summary>
        /// The argument or input field that the part belongs to, or <see langword="null"/> for the argument that the walk of
        /// the value started at: the argument is not known until the diagnostics are reported, as a default value is used by
        /// as many arguments as there are uses of its variable.
        /// </summary>
        Name : string | null
        /// The input type that lacks a field, or an empty string
        TypeName : string
        /// The field that is missing or unknown, or the variable that is used, or an empty string
        FieldName : string
    }

    /// Everything that is wrong with a value coerced to a type, in the order in which its errors are reported
    type private ValueDiagnostics = {
        /// All the diagnostics in order
        Events : ResizeArray<Diagnostic>
        /// The positions of the events that are errors, that is, all but the uses of variables
        Reasons : ResizeArray<int>
        /// The positions of the uses of each variable in the events, so that the uses of the variables that cause errors
        /// are found without going through the others
        Uses : Dictionary<string, ResizeArray<int>>
    } with

        static member Create () = {
            Events = ResizeArray ()
            Reasons = ResizeArray ()
            Uses = Dictionary<string, ResizeArray<int>> (StringComparer.Ordinal)
        }

    /// The diagnostics of every value that has none, which nobody adds to
    let private noDiagnostics = ValueDiagnostics.Create ()

    /// What makes the use of a variable an error in the operation that defines it
    type private VariableErrors =
        /// The default value of the variable can not be coerced to the type of the variable, so each use is an error for
        /// everything that is wrong with it
        | InvalidDefaultValue of ValueDiagnostics
        /// The type of the variable is not an input type that the schema defines, so each use is an error
        | UnknownType

    /// Collects the diagnostics that the walk of a value finds
    [<Sealed>]
    type private DiagnosticsBuilder
        /// <param name="limit">The number of errors beyond which no more are reported, so the rest of the value is not walked.</param>
        (limit : int) =

        // Most values are right, so the collections are created for the first diagnostic only
        let mutable diagnostics = noDiagnostics

        // Adds the diagnostic and returns its position
        let add (diagnostic : Diagnostic) =
            if diagnostics.Events.Count = 0 then
                diagnostics <- ValueDiagnostics.Create ()
            diagnostics.Events.Add diagnostic
            diagnostics.Events.Count - 1

        /// Whether more errors are found than are reported
        member _.IsFull = diagnostics.Reasons.Count > limit

        /// Adds what is wrong with the part of the value that has the name
        member _.AddReason (kind : DiagnosticKind, name : string | null, typeName : string, fieldName : string) =
            let position = add { Kind = kind; Name = name; TypeName = typeName; FieldName = fieldName }
            diagnostics.Reasons.Add position

        /// Adds the use of a variable in the part of the value that has the name
        member _.AddUse (variableName : string, name : string | null) =
            let position = add { Kind = DiagnosticKind.VariableUse; Name = name; TypeName = ""; FieldName = variableName }
            match diagnostics.Uses.TryGetValue variableName with
            | true, positions -> positions.Add position
            | false, _ ->
                let positions = ResizeArray<int> ()
                positions.Add position
                diagnostics.Uses.Add (variableName, positions)

        /// The diagnostics collected
        member _.Diagnostics = diagnostics

    /// <summary>
    /// The state of the input value rule for one document: the values already found coercible, what is wrong with the
    /// others, and the input fields of the types met so far.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Every operation checks the argument values of the fragments it spreads, so the values of a fragment spread by
    /// thousands of operations would be checked thousands of times. Whether a value can be coerced does not depend on
    /// the operation, except through the default values of the variables used in it, so each value is checked once,
    /// and each operation looks only for the variables whose default values are wrong in it.
    /// </para>
    /// <para>
    /// The same goes for the value that can not be coerced: what is wrong with it is found once, and each operation that
    /// reports it reads that again with its own path, instead of walking the whole value again.
    /// </para>
    /// </remarks>
    [<Sealed>]
    type private InputValueState
        /// <param name="schemaInfo">The schema the document is validated against.</param>
        (schemaInfo : SchemaInfo) =

        let usedVariables = Dictionary<struct (InputValue * IntrospectionTypeRef), HashSet<string> voption> (valueTypeComparer)

        let literalDiagnostics = Dictionary<struct (InputValue * IntrospectionTypeRef), ValueDiagnostics> (valueTypeComparer)

        let inputFields = Dictionary<string, struct (Dictionary<string, IntrospectionTypeRef> * string[])> (StringComparer.Ordinal)

        // The input fields of a type by name, and the names of those that must be given in the order of the names, found
        // once for every type: finding them for every object value would take time proportional to the fields of the type
        // for each value
        let getInputFields (inputType : IntrospectionType) =
            match inputFields.TryGetValue inputType.Name with
            | true, found -> found
            | false, _ ->
                let fields = inputType.InputFields |> ValueOption.defaultValue [||]
                let types = Dictionary<string, IntrospectionTypeRef> (fields.Length, StringComparer.Ordinal)
                for field in fields do
                    // The last field of a name wins, which is how the fields of a type were found when each value built a map
                    types[field.Name] <- field.Type
                let required = [|
                    for KeyValue (name, fieldType) in types do
                        if fieldType.Kind = TypeKind.NON_NULL then
                            name
                |]
                Array.Sort (required, StringComparer.Ordinal)
                let found = struct (types, required)
                inputFields.Add (inputType.Name, found)
                found

        // A custom input type, such as the object list filter, is introspected without fields: it reads its value itself
        let isCustomInputType (inputType : IntrospectionType) =
            match inputType.InputFields with
            | ValueSome [||] -> true
            | _ -> false

        // The variables of the value that is walked. Most values use none, so a set is created for the first variable only
        let mutable used = noVariables

        // Whether the value can be coerced to the type apart from the variables in it, whose names are added to the used ones
        let rec isCoercible (typeRef : IntrospectionTypeRef) (value : InputValue) =
            match value with
            | NullValue -> typeRef.Kind <> TypeKind.NON_NULL
            | _ when typeRef.Kind = TypeKind.NON_NULL -> isCoercible typeRef.OfType.Value value
            | IntValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome ("ID" | "Int" | "Long" | "Float"), TypeKind.SCALAR -> true
                | _ -> false
            | FloatValue _ -> typeRef.Kind = TypeKind.SCALAR && typeRef.Name = ValueSome "Float"
            | BooleanValue _ -> typeRef.Kind = TypeKind.SCALAR && typeRef.Name = ValueSome "Boolean"
            | StringValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome typeName, TypeKind.SCALAR -> not (Array.contains typeName nonStringScalars)
                | ValueSome typeName, TypeKind.INPUT_OBJECT -> typeName = FileType.Name
                | _ -> false
            | EnumValue _ -> typeRef.Kind = TypeKind.ENUM
            | ListValue values ->
                match typeRef.Kind with
                | TypeKind.LIST when typeRef.OfType.IsSome ->
                    values
                    |> List.forall (isCoercible typeRef.OfType.Value)
                | _ -> false
            | ObjectValue props ->
                match typeRef.Kind with
                | TypeKind.OBJECT
                | TypeKind.INTERFACE
                | TypeKind.UNION
                | TypeKind.INPUT_OBJECT when typeRef.Name.IsSome ->
                    match schemaInfo.TryGetTypeByRef typeRef with
                    | ValueSome inputType when isCustomInputType inputType -> true
                    | ValueSome inputType ->
                        let struct (fieldTypes, requiredFields) = getInputFields inputType
                        requiredFields |> Array.forall props.ContainsKey
                        && props
                           |> Map.forall (fun fieldName fieldValue ->
                               match fieldTypes.TryGetValue fieldName with
                               | true, fieldType -> isCoercible fieldType fieldValue
                               | false, _ -> false
                           )
                    | ValueNone -> false
                | _ -> false
            | VariableName variableName ->
                // Every operation goes through the variables listed, so a variable is listed once however often the value uses it:
                // the diagnostic of each use is left to walk
                if used.Count = 0 then
                    used <- HashSet<string> (StringComparer.Ordinal)
                used.Add variableName |> ignore
                true

        // Finds in order what is wrong with the value, as the errors of the value are reported, and the variables used in it:
        // the rest of the value is not walked once more errors are found than are reported
        let rec walk
            (inDefaultValue : bool)
            (typeRef : IntrospectionTypeRef)
            (name : string | null)
            (value : InputValue)
            (builder : DiagnosticsBuilder)
            : unit =
            let notCoercible () = builder.AddReason (DiagnosticKind.NotCoercible, name, "", "")
            match value with
            | NullValue when typeRef.Kind = TypeKind.NON_NULL -> builder.AddReason (DiagnosticKind.NullForNonNull, name, "", "")
            | NullValue -> ()
            | _ when typeRef.Kind = TypeKind.NON_NULL -> walk inDefaultValue typeRef.OfType.Value name value builder
            | IntValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome ("ID" | "Int" | "Long" | "Float"), TypeKind.SCALAR -> ()
                | _ -> notCoercible ()
            | FloatValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome "Float", TypeKind.SCALAR -> ()
                | _ -> notCoercible ()
            | BooleanValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome "Boolean", TypeKind.SCALAR -> ()
                | _ -> notCoercible ()
            | StringValue _ ->
                match typeRef.Name, typeRef.Kind with
                | ValueSome typeName, TypeKind.SCALAR when not (Array.contains typeName nonStringScalars) -> ()
                | ValueSome typeName, TypeKind.INPUT_OBJECT when typeName = FileType.Name -> ()
                | _ -> notCoercible ()
            | EnumValue _ ->
                match typeRef.Kind with
                | TypeKind.ENUM -> ()
                | _ -> notCoercible ()
            | ListValue values ->
                match typeRef.Kind with
                | TypeKind.LIST when typeRef.OfType.IsSome ->
                    let itemType = typeRef.OfType.Value
                    let mutable rest = values
                    while not builder.IsFull && not rest.IsEmpty do
                        walk inDefaultValue itemType name rest.Head builder
                        rest <- rest.Tail
                | _ -> notCoercible ()
            | ObjectValue props ->
                match typeRef.Kind with
                | TypeKind.OBJECT
                | TypeKind.INTERFACE
                | TypeKind.UNION
                | TypeKind.INPUT_OBJECT when typeRef.Name.IsSome ->
                    match schemaInfo.TryGetTypeByRef typeRef with
                    | ValueSome inputType when isCustomInputType inputType -> ()
                    | ValueSome inputType ->
                        let struct (fieldTypes, requiredFields) = getInputFields inputType
                        // The fields that are missing come before the fields given, each in the order of the names
                        let mutable index = 0
                        while not builder.IsFull && index < requiredFields.Length do
                            let field = requiredFields[index]
                            if not (props.ContainsKey field) then
                                builder.AddReason (DiagnosticKind.MissingField, name, typeRef.Name.Value, field)
                            index <- index + 1
                        use fields = (props :> seq<KeyValuePair<string, InputValue>>).GetEnumerator ()
                        while not builder.IsFull && fields.MoveNext () do
                            let (KeyValue (fieldName, fieldValue)) = fields.Current
                            match fieldTypes.TryGetValue fieldName with
                            | true, fieldType -> walk inDefaultValue fieldType fieldName fieldValue builder
                            | false, _ -> builder.AddReason (DiagnosticKind.UnknownField, name, "", fieldName)
                    | ValueNone -> notCoercible ()
                | _ -> notCoercible ()
            // A default value must be a constant, so a variable in it is reported by validateVariableDefaultValuesAreConstant
            // instead of followed: following it could loop forever, as in query ($a: Int = $a)
            | VariableName _ when inDefaultValue -> ()
            | VariableName variableName -> builder.AddUse (variableName, name)

        let findDiagnostics (inDefaultValue : bool) (typeRef : IntrospectionTypeRef) (value : InputValue) =
            let builder = DiagnosticsBuilder (ErrorLimit.current ())
            walk inDefaultValue typeRef null value builder
            builder.Diagnostics

        /// The names of the variables used in a value, when the value can be coerced to the type apart from them, and nothing
        /// when it cannot.
        member _.TryGetUsedVariables (typeRef : IntrospectionTypeRef, value : InputValue) =
            let key = struct (value, typeRef)
            match usedVariables.TryGetValue key with
            | true, found -> found
            | false, _ ->
                used <- noVariables
                let found = if isCoercible typeRef value then ValueSome used else ValueNone
                usedVariables.Add (key, found)
                found

        /// <summary>
        /// What is wrong with the value, apart from the default values of the variables used in it, which are reported
        /// where the variables are used.
        /// </summary>
        /// <remarks>
        /// The value is walked once for each type that it is coerced to, whichever arguments use it: the errors are made
        /// up of the diagnostics when they are reported.
        /// </remarks>
        member _.GetDiagnostics (typeRef : IntrospectionTypeRef, value : InputValue) =
            let key = struct (value, typeRef)
            match literalDiagnostics.TryGetValue key with
            | true, found -> found
            | false, _ ->
                let found = findDiagnostics false typeRef value
                literalDiagnostics.Add (key, found)
                found

        /// <summary>
        /// What makes the use of a variable an error in the operation that defines it, or nothing when a value may use it.
        /// </summary>
        member _.TryGetVariableErrors (definition : VariableDefinition) =
            match definition.DefaultValue with
            | Some defaultValue ->
                match schemaInfo.TryGetInputType definition.Type with
                | Some variableType ->
                    // A default value must be a constant: the variables in it are reported by
                    // validateVariableDefaultValuesAreConstant and never followed, so only the rest of the value is checked
                    let diagnostics = findDiagnostics true variableType defaultValue
                    if diagnostics.Reasons.Count > 0 then
                        ValueSome (InvalidDefaultValue diagnostics)
                    else
                        ValueNone
                | None -> ValueSome UnknownType
            | None -> ValueNone

    /// Whether a value uses none of the variables whose use is an error in an operation
    let private usesNoneOf (invalidVariables : IReadOnlyDictionary<string, VariableErrors>) (used : HashSet<string>) =
        // The variables of most operations are all right. Otherwise the smaller of the two sets is walked: an operation
        // spreading a fragment that uses thousands of variables would walk all of them to find the few that are wrong in it
        invalidVariables.Count = 0
        || (if invalidVariables.Count <= used.Count then
                invalidVariables.Keys
                |> Seq.forall (fun name -> not (used.Contains name))
            else
                used
                |> Seq.forall (fun name -> not (invalidVariables.ContainsKey name)))

    /// The message of the error that a diagnostic is reported as, for the argument that the walk of the value started at
    let private describe (argumentName : string) (diagnostic : Diagnostic) =
        let name =
            match diagnostic.Name with
            | null -> argumentName
            | name -> name
        match diagnostic.Kind with
        | DiagnosticKind.NullForNonNull ->
            $"Argument '%s{name}' value can not be coerced. It's type is non-nullable but the argument has a null value."
        | DiagnosticKind.MissingField ->
            $"Can not coerce argument '%s{name}'. Argument definition '%s{diagnostic.TypeName}' have a required field '%s{diagnostic.FieldName}', but that field does not exist in the literal value for the argument."
        | DiagnosticKind.UnknownField ->
            $"Can not coerce argument '%s{name}'. The field '%s{diagnostic.FieldName}' is not a valid field in the argument definition."
        // The use of a variable is only an error when the type of the variable is not known, and then the value can not
        // be coerced like any other
        | DiagnosticKind.NotCoercible
        | DiagnosticKind.VariableUse ->
            $"Argument field or value named '%s{name}' can not be coerced. It does not match a valid literal representation for the type."

    /// <summary>
    /// A cursor over the positions, in order, of the events of a value that are errors in an operation: either the errors of
    /// the value apart from the variables in it, or the uses of a single variable.
    /// </summary>
    [<Sealed>]
    type private ErrorPositions
        /// <param name="positions">The positions in the events of the value, in order, of at least one event.</param>
        /// <param name="variableErrors">
        /// What makes each use an error, for the uses of a variable, or nothing for the errors of the value.
        /// </param>
        (positions : ResizeArray<int>, variableErrors : VariableErrors voption) =

        let mutable index = 0

        /// What makes each use an error, for the uses of a variable, or nothing for the errors of the value apart from the
        /// variables in it
        member _.VariableErrors = variableErrors

        /// The position of the event that is next
        member _.Current = positions[index]

        /// Moves on to the next event, and whether there is one
        member _.MoveNext () =
            index <- index + 1
            index < positions.Count

    /// Orders the cursors by the position each is at. No two are at the same position, as an event is an error of the value
    /// or a use of one variable, so a sorted set of them keeps every one.
    let private byCurrentPosition =
        Comparer<ErrorPositions>.Create (fun first second -> first.Current.CompareTo second.Current)

    /// <summary>
    /// Checks the values of the arguments of a selected field in an operation.
    /// </summary>
    /// <param name="state">What is known about the values of the document.</param>
    /// <param name="invalidVariables">The variables of the operation whose use is an error, by name.</param>
    /// <param name="selection">The field, with the path that its errors are reported at.</param>
    let private checkInputValue
        (state : InputValueState)
        (invalidVariables : IReadOnlyDictionary<string, VariableErrors>)
        (selection : SelectionInfo)
        =
        let report (message : string) = AstError.AsResult (message, selection.Path)
        // Reports every error of the value in order, from what was found in the value once: run only once the value is known
        // not to coerce, or to use a variable whose use is an error, so that a valid value is walked once per document
        // instead of once per operation, and an invalid value is walked once instead of once per operation reporting it
        let reportDiagnostics (argumentName : string) (diagnostics : ValueDiagnostics) =
            // The errors of the value apart from the variables in it, and the uses of the variables whose use is an error: the
            // other uses are not gone through
            let pending = SortedSet<ErrorPositions> (byCurrentPosition)
            if diagnostics.Reasons.Count > 0 then
                pending.Add (ErrorPositions (diagnostics.Reasons, ValueNone)) |> ignore
            let consider (usePositions : ResizeArray<int>) (variableErrors : VariableErrors) =
                pending.Add (ErrorPositions (usePositions, ValueSome variableErrors))
                |> ignore
            // The smaller of the invalid variables of the operation and those of the value is walked, as in usesNoneOf
            let uses = diagnostics.Uses
            if invalidVariables.Count <= uses.Count then
                for KeyValue (variableName, variableErrors) in invalidVariables do
                    match uses.TryGetValue variableName with
                    | true, usePositions -> consider usePositions variableErrors
                    | false, _ -> ()
            else
                for KeyValue (variableName, usePositions) in uses do
                    match invalidVariables.TryGetValue variableName with
                    | true, variableErrors -> consider usePositions variableErrors
                    | false, _ -> ()
            // The errors are made one at a time, in the order of the value, and handed to a single collector, so the replay
            // stops at the limit even when a single use of a variable adds more errors than that, and the uses that follow are
            // not looked at.
            seq {
                while pending.Count > 0 do
                    let source = pending.Min
                    pending.Remove source |> ignore
                    let diagnostic = diagnostics.Events[source.Current]
                    if source.MoveNext () then
                        pending.Add source |> ignore
                    match source.VariableErrors with
                    | ValueSome (InvalidDefaultValue defaults) ->
                        // The default value is reported for the argument or input field that uses the variable
                        let useName =
                            match diagnostic.Name with
                            | null -> argumentName
                            | useName -> useName
                        for reason in defaults.Events do
                            yield report (describe useName reason)
                    | ValueSome UnknownType
                    | ValueNone -> yield report (describe argumentName diagnostic)
            }
            |> ValidationResult.collect id
        selection.Field.Arguments
        |> ValidationResult.collect (fun arg ->
            match selection.InputValues |> Array.vtryFind (fun x -> x.Name = arg.Name) with
            | ValueSome input ->
                match state.TryGetUsedVariables (input.Type, arg.Value) with
                | ValueSome used when used |> usesNoneOf invalidVariables -> Success
                | _ -> reportDiagnostics arg.Name (state.GetDiagnostics (input.Type, arg.Value))
            | ValueNone -> Success
        )

    /// The variables whose use is an error in a fragment, or in an operation that has no variables
    let private noInvalidVariables : IReadOnlyDictionary<string, VariableErrors> =
        Dictionary<string, VariableErrors> (StringComparer.Ordinal)

    /// <summary>
    /// The variables of an operation whose use is an error, by name, the first definition of a name winning as in the rest of
    /// validation.
    /// </summary>
    /// <remarks>
    /// Every operation looks for these variables in each field of the fragments it spreads, so the variables that values may
    /// use, which are all of them in most operations, are left out.
    /// </remarks>
    let private invalidVariablesOf
        (state : InputValueState)
        (definitions : VariableDefinition list)
        : IReadOnlyDictionary<string, VariableErrors> =
        match definitions with
        | [] -> noInvalidVariables
        | _ ->
            let names = HashSet<string> (StringComparer.Ordinal)
            let invalidVariables = Dictionary<string, VariableErrors> (StringComparer.Ordinal)
            for definition in definitions do
                if names.Add definition.VariableName then
                    state.TryGetVariableErrors definition
                    |> ValueOption.iter (fun variableErrors -> invalidVariables.Add (definition.VariableName, variableErrors))
            invalidVariables

    /// The variables that the arguments of the field use, each once however many of the arguments use it
    let private variablesUsedBy (state : InputValueState) (selection : SelectionInfo) =
        let mutable names = noVariables
        for arg in selection.Field.Arguments do
            match selection.InputValues |> Array.vtryFind (fun x -> x.Name = arg.Name) with
            | ValueSome input ->
                match state.TryGetUsedVariables (input.Type, arg.Value) with
                | ValueSome used when used.Count > 0 ->
                    if names.Count = 0 then
                        names <- HashSet<string> (StringComparer.Ordinal)
                    names.UnionWith used
                | _ -> ()
            | ValueNone -> ()
        names

    /// <summary>
    /// The input value rule.
    /// </summary>
    /// <remarks>
    /// Like every rule, it stops collecting errors once it has found more than <see cref="ErrorLimit"/> allows, however
    /// the errors are nested in the value that causes them.
    /// </remarks>
    let internal validateInputValues (ctx : ValidationContext) =
        let state = InputValueState ctx.Schema
        // The literal values of a field are the same in every definition that selects it, so once they pass, only the
        // variables that the field uses are left to check in the definitions that follow
        let usedVariables = Dictionary<struct (Field * string * bool), HashSet<string>> (selectedFieldComparer)
        let checkField (invalidVariables : IReadOnlyDictionary<string, VariableErrors>) (selection : SelectionInfo) =
            let field = selectedField selection
            match usedVariables.TryGetValue field with
            | true, used when used |> usesNoneOf invalidVariables -> Success
            | _ ->
                let result = checkInputValue state invalidVariables selection
                if result.IsSuccess then
                    usedVariables[field] <- variablesUsedBy state selection
                result
        // Without fragments a field is of one definition only, so nothing has to be remembered for the others
        let checkField = if ctx.InlinableFragments.Count = 0 then checkInputValue state else checkField
        ctx.Definitions
        |> ValidationResult.collect (fun def ->
            let struct (variableDefinitions, selectionSet) =
                match def with
                | OperationDefinitionInfo odef -> struct (odef.Definition.VariableDefinitions, odef.SelectionSet)
                | FragmentDefinitionInfo fdef -> struct ([], fdef.SelectionSet)
            // The variables, and so the outcome of the check, are those of one definition
            let check = checkOncePerField ctx (checkField (invalidVariablesOf state variableDefinitions))
            selectionSet
            |> ValidationResult.collect (fun selection ->
                // A field without arguments has no values to check, so it is not remembered either
                if selection.Field.Arguments.IsEmpty then Success else check selection
            )
        )

    let rec private getDistinctDirectiveNamesInSelection (path : FieldPath) (selection : Selection) : (FieldPath * Set<string>) list =
        match selection with
        | Field field ->
            let path = box field.AliasOrName :: path
            let fieldDirectives = [ path, field.Directives |> Seq.map _.Name |> Set.ofSeq ]
            let selectionSetDirectives =
                field.SelectionSet
                |> List.collect (getDistinctDirectiveNamesInSelection path)
            fieldDirectives |> List.append selectionSetDirectives
        | InlineFragment frag -> getDistinctDirectiveNamesInDefinition path (FragmentDefinition frag)
        | FragmentSpread spread -> [
            path,
            spread.Directives
            |> Seq.map _.Name
            |> Set.ofSeq
          ]

    and private getDistinctDirectiveNamesInDefinition (path : FieldPath) (frag : Definition) : (FieldPath * Set<string>) list =
        let fragDirectives = [ path, frag.Directives |> Seq.map _.Name |> Set.ofSeq ]
        let selectionSetDirectives =
            frag.SelectionSet
            |> List.collect (getDistinctDirectiveNamesInSelection path)
        fragDirectives @ selectionSetDirectives

    let internal validateDirectivesDefined (ctx : ValidationContext) =
        ctx.Definitions
        |> List.collect (fun def ->
            let path =
                match def.Name with
                | ValueSome name -> [ box name ]
                | ValueNone -> []
            getDistinctDirectiveNamesInDefinition path def.Definition)
        |> ValidationResult.collect (fun (path, names) ->
            names
            |> ValidationResult.collect (fun name ->
                if
                    ctx.Schema.Directives
                    |> Array.exists (fun x -> x.Name = name)
                then
                    Success
                else
                    AstError.AsResult ($"Directive '%s{name}' is not defined in the schema.", path)))

    let private validateDirective
        (schemaInfo : SchemaInfo)
        (path : FieldPath)
        (location : DirectiveLocation)
        (onError : Directive -> string)
        (directive : Directive)
        =
        schemaInfo.Directives
        |> ValidationResult.collect (fun d ->
            if d.Name = directive.Name then
                if d.Locations |> Array.contains location then
                    Success
                else
                    AstError.AsResult (onError directive, path)
            else
                Success)

    type private InlineFragmentContext = {
        Schema : SchemaInfo
        FragmentDefinitions : FragmentDefinition list
        Path : FieldPath
        Directives : Directive list
        SelectionSet : Selection list
    }

    let rec private checkDirectivesInValidLocationOnInlineFragment (ctx : InlineFragmentContext) =
        let directivesValid =
            ctx.Directives
            |> ValidationResult.collect (
                validateDirective ctx.Schema ctx.Path DirectiveLocation.INLINE_FRAGMENT (fun d ->
                    $"An inline fragment has a directive '%s{d.Name}', but this directive location is not supported by the schema definition.")
            )
        let directivesValidInSelectionSet =
            ctx.SelectionSet
            |> ValidationResult.collect (checkDirectivesInValidLocationOnSelection ctx.Schema ctx.FragmentDefinitions ctx.Path)
        directivesValid @@ directivesValidInSelectionSet

    and private checkDirectivesInValidLocationOnSelection
        (schemaInfo : SchemaInfo)
        (fragmentDefinitions : FragmentDefinition list)
        (path : FieldPath)
        =
        function
        | Field field ->
            let path = box field.AliasOrName :: path
            let directivesValid =
                field.Directives
                |> ValidationResult.collect (
                    validateDirective schemaInfo path DirectiveLocation.FIELD (fun directiveDef ->
                        $"Field or alias '%s{field.AliasOrName}' has a directive '%s{directiveDef.Name}', but this directive location is not supported by the schema definition.")
                )
            let directivesValidInSelectionSet =
                field.SelectionSet
                |> ValidationResult.collect (checkDirectivesInValidLocationOnSelection schemaInfo fragmentDefinitions path)
            directivesValid @@ directivesValidInSelectionSet
        | InlineFragment frag ->
            let fragCtx = {
                Schema = schemaInfo
                FragmentDefinitions = fragmentDefinitions
                Path = path
                Directives = frag.Directives
                SelectionSet = frag.SelectionSet
            }
            checkDirectivesInValidLocationOnInlineFragment fragCtx
        | _ -> Success // We don't validate spreads here, they are being validated in another function

    type private FragmentSpreadContext = {
        Schema : SchemaInfo
        FragmentDefinitions : FragmentDefinition list
        Path : FieldPath
        FragmentName : string
        Directives : Directive list
        SelectionSet : Selection list
    }

    let rec private checkDirectivesInValidLocationOnFragmentSpread (ctx : FragmentSpreadContext) =
        let directivesValid =
            ctx.Directives
            |> ValidationResult.collect (
                validateDirective ctx.Schema ctx.Path DirectiveLocation.FRAGMENT_SPREAD (fun d ->
                    $"Fragment '%s{ctx.FragmentName}' has a directive '%s{d.Name}', but this directive location is not supported by the schema definition.")
            )
        let directivesValidInSelectionSet =
            ctx.SelectionSet
            |> ValidationResult.collect (checkDirectivesInValidLocationOnSelection ctx.Schema ctx.FragmentDefinitions ctx.Path)
        directivesValid @@ directivesValidInSelectionSet

    let private checkDirectivesInOperation
        (schemaInfo : SchemaInfo)
        (fragmentDefinitions : FragmentDefinition list)
        (path : FieldPath)
        (operation : OperationDefinition)
        =
        let expectedLocation =
            match operation.OperationType with
            | Query -> DirectiveLocation.QUERY
            | Mutation -> DirectiveLocation.MUTATION
            | Subscription -> DirectiveLocation.SUBSCRIPTION
        let directivesValid =
            operation.Directives
            |> ValidationResult.collect (
                validateDirective schemaInfo path expectedLocation (fun directiveDef ->
                    match operation.Name with
                    | ValueSome operationName ->
                        $"%s{operation.OperationType.ToString ()} operation '%s{operationName}' has a directive '%s{directiveDef.Name}', but this directive location is not supported by the schema definition."
                    | ValueNone ->
                        $"This %s{operation.OperationType.ToString ()} operation has a directive '%s{directiveDef.Name}', but this directive location is not supported by the schema definition.")
            )
        let directivesValidInSelectionSet =
            operation.SelectionSet
            |> ValidationResult.collect (checkDirectivesInValidLocationOnSelection schemaInfo fragmentDefinitions path)
        directivesValid @@ directivesValidInSelectionSet

    let internal validateDirectivesAreInValidLocations (ctx : ValidationContext) =
        let fragmentDefinitions = ctx.FragmentDefinitions |> List.map _.Definition
        ctx.Document.Definitions
        |> ValidationResult.collect (fun def ->
            let path = def.Name |> ValueOption.map box |> ValueOption.toList
            match def with
            | OperationDefinition odef -> checkDirectivesInOperation ctx.Schema fragmentDefinitions path odef
            | FragmentDefinition frag when frag.Name.IsSome ->
                let fragCtx = {
                    Schema = ctx.Schema
                    FragmentDefinitions = fragmentDefinitions
                    Path = path
                    FragmentName = frag.Name.Value
                    Directives = frag.Directives
                    SelectionSet = frag.SelectionSet
                }
                checkDirectivesInValidLocationOnFragmentSpread fragCtx
            | _ -> Success)

    let rec private getDirectiveNamesInSelection (path : FieldPath) (selection : Selection) : (FieldPath * string list) list =
        match selection with
        | Field field ->
            let path = box field.AliasOrName :: path
            let fieldDirectives = [ path, field.Directives |> List.map _.Name ]
            let selectionSetDirectives =
                field.SelectionSet
                |> List.collect (getDirectiveNamesInSelection path)
            fieldDirectives |> List.append selectionSetDirectives
        | InlineFragment frag -> getDirectiveNamesInDefinition path (FragmentDefinition frag)
        | FragmentSpread spread -> [ path, spread.Directives |> List.map _.Name ]

    and private getDirectiveNamesInDefinition (path : FieldPath) (frag : Definition) : (FieldPath * string list) list =
        let fragDirectives = [ path, frag.Directives |> List.map _.Name ]
        let selectionSetDirectives =
            frag.SelectionSet
            |> List.collect (getDirectiveNamesInSelection path)
        fragDirectives |> List.append selectionSetDirectives

    let internal validateUniqueDirectivesPerLocation (ctx : ValidationContext) =
        ctx.Definitions
        |> List.collect (fun def ->
            let path =
                match def.Name with
                | ValueSome name -> [ box name ]
                | ValueNone -> []
            let defDirectives = path, def.Directives |> List.map _.Name
            let selectionSetDirectives =
                def.Definition.SelectionSet
                |> List.collect (getDirectiveNamesInSelection path)
            defDirectives :: selectionSetDirectives)
        |> ValidationResult.collect (fun (path, directives) ->
            directives
            |> Seq.countBy id
            |> ValidationResult.collect (fun (name, count) ->
                if count <= 1 then
                    Success
                else
                    AstError.AsResult (
                        $"Directive '%s{name}' appears %i{count} times in the location it is used. Directives must be unique in their locations.",
                        path
                    )))

    let internal validateVariableUniqueness (ctx : ValidationContext) =
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def ->
                def.VariableDefinitions
                // Two variables of one name are duplicates whatever their types and default values are. Counting the whole
                // definitions would also compare each with every other one of the same hash code, which is easy to forge
                |> List.countBy _.VariableName
                |> ValidationResult.collect (fun (variableName, count) ->
                    match def.Name with
                    | _ when count < 2 -> Success
                    | ValueSome operationName ->
                        AstError.AsResult
                            $"A variable '$%s{variableName}' in operation '%s{operationName}' is declared %i{count} times. Variables must be unique in their operations."
                    | ValueNone ->
                        AstError.AsResult
                            $"A variable '$%s{variableName}' is declared %i{count} times in the operation. Variables must be unique in their operations."
                )
            | _ -> Success)

    let internal validateVariablesAsInputTypes (ctx : ValidationContext) =
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def ->
                def.VariableDefinitions
                |> ValidationResult.collect (fun var ->
                    match def.Name, ctx.Schema.TryGetInputType (var.Type) with
                    | ValueSome operationName, None ->
                        AstError.AsResult (
                            $"A variable '$%s{var.VariableName}' in operation '%s{operationName}' has a type that is not an input type defined by the schema (%s{var.Type.ToString ()})."
                        )
                    | ValueNone, None ->
                        AstError.AsResult (
                            $"A variable '$%s{var.VariableName}' has a type is not an input type defined by the schema (%s{var.Type.ToString ()})."
                        )
                    | _ -> Success)
            | _ -> Success)

    /// Whether the value holds a variable. The document limits bound the nesting of default values too, so it is safe to recurse
    let rec private holdsVariable (value : InputValue) =
        match value with
        | VariableName _ -> true
        | ObjectValue fields -> fields |> Map.exists (fun _ field -> holdsVariable field)
        | ListValue items -> items |> List.exists holdsVariable
        | _ -> false

    /// <summary>
    /// Reports the variables whose default value uses a variable.
    /// </summary>
    /// <remarks>
    /// The grammar of GraphQL only allows constants as default values, but the parser accepts variables in them. The other
    /// rules never follow such a variable: following it could loop forever, as in <c>query ($a: Int = $a)</c>.
    /// </remarks>
    let internal validateVariableDefaultValuesAreConstant (ctx : ValidationContext) =
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def ->
                def.VariableDefinitions
                |> ValidationResult.collect (fun var ->
                    match var.DefaultValue, def.Name with
                    | Some value, ValueSome operationName when holdsVariable value ->
                        AstError.AsResult
                            $"The default value of variable '$%s{var.VariableName}' in operation '%s{operationName}' uses a variable. Default values must be constants."
                    | Some value, ValueNone when holdsVariable value ->
                        AstError.AsResult
                            $"The default value of variable '$%s{var.VariableName}' uses a variable. Default values must be constants."
                    | _ -> Success
                )
            | _ -> Success
        )

    let private checkVariablesDefinedInDirective (variableDefinitions : Set<string>) (path : FieldPath) (directive : Directive) =
        directive.Arguments
        |> ValidationResult.collect (fun arg ->
            match arg.Value with
            | VariableName varName ->
                if variableDefinitions |> Set.contains varName then
                    Success
                else
                    AstError.AsResult (
                        $"A variable '%s{varName}' is referenced in an argument '%s{arg.Name}' of directive '%s{directive.Name}' of field with alias or name '%O{path.Head}', but that variable is not defined in the operation.",
                        path
                    )
            | _ -> Success)

    let rec private checkVariablesDefinedInSelection
        (fragmentDefinitions : FragmentDefinition list)
        (variableDefinitions : Set<string>)
        (path : FieldPath)
        =
        function
        | Field field ->
            let path = box field.AliasOrName :: path
            let variablesValid =
                field.Arguments
                |> ValidationResult.collect (fun arg ->
                    match arg.Value with
                    | VariableName varName ->
                        if variableDefinitions |> Set.contains varName then
                            Success
                        else
                            AstError.AsResult (
                                $"A variable '$%s{varName}' is referenced in argument '%s{arg.Name}' of field with alias or name '%s{field.AliasOrName}', but that variable is not defined in the operation."
                            )
                    | _ -> Success)
            variablesValid
            @@ (field.SelectionSet
                |> ValidationResult.collect (checkVariablesDefinedInSelection fragmentDefinitions variableDefinitions path))
            @@ (field.Directives
                |> ValidationResult.collect (checkVariablesDefinedInDirective variableDefinitions path))
        | InlineFragment frag ->
            let variablesValid =
                frag.SelectionSet
                |> ValidationResult.collect (checkVariablesDefinedInSelection fragmentDefinitions variableDefinitions path)
            variablesValid
            @@ (frag.Directives
                |> ValidationResult.collect (checkVariablesDefinedInDirective variableDefinitions path))
        | _ -> Success // Spreads can't have variable definitions

    let internal validateVariablesUsesDefined (ctx : ValidationContext) =
        let fragmentDefinitions = getFragmentDefinitions ctx.Document
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def ->
                let path = def.Name |> ValueOption.map box |> ValueOption.toList
                let varNames =
                    def.VariableDefinitions
                    |> Seq.map _.VariableName
                    |> Set.ofSeq
                def.SelectionSet
                |> ValidationResult.collect (checkVariablesDefinedInSelection fragmentDefinitions varNames path)
            | _ -> Success)

    /// <summary>
    /// The names of the variables a selection set uses itself, in the arguments and directives of its selections and in
    /// the given directives, and the names of the fragments it spreads, whose variables are not followed.
    /// </summary>
    /// <remarks>
    /// One iterative pass, which does not depend on the number of variables: searching for each variable separately is
    /// quadratic in the size of the document.
    /// </remarks>
    let private getOwnVariableUsages (directives : Directive list) (selectionSet : Selection list) =
        let used = HashSet<string> (StringComparer.Ordinal)
        let spreads = ResizeArray<string> ()
        let pendingValues = Stack<InputValue> ()
        let pendingSelectionSets = Stack<Selection list> ()
        let addValue (value : InputValue) =
            match value with
            | VariableName name -> used.Add name |> ignore
            // Only lists and objects are left for later, so a list of many numbers takes no memory here
            | ListValue _
            | ObjectValue _ -> pendingValues.Push value
            | _ -> ()
        let addArguments (arguments : Argument list) =
            for argument in arguments do
                addValue argument.Value
        let addDirectives (directives : Directive list) =
            for directive in directives do
                addArguments directive.Arguments
        addDirectives directives
        pendingSelectionSets.Push selectionSet
        while pendingSelectionSets.Count > 0 do
            for selection in pendingSelectionSets.Pop () do
                addDirectives selection.Directives
                match selection with
                | Field field ->
                    addArguments field.Arguments
                    pendingSelectionSets.Push field.SelectionSet
                | InlineFragment fragment -> pendingSelectionSets.Push fragment.SelectionSet
                | FragmentSpread spread -> spreads.Add spread.Name
            while pendingValues.Count > 0 do
                match pendingValues.Pop () with
                | ObjectValue fields -> fields |> Map.iter (fun _ value -> addValue value)
                | ListValue values ->
                    for value in values do
                        addValue value
                | _ -> ()
        struct (used, spreads)

    /// Removes the names the set of used names holds from the set of names, enumerating the smaller of the two sets
    let private removeUsed (names : HashSet<string>) (used : HashSet<string>) =
        if used.Count < names.Count then
            names.ExceptWith used
        else
            names.RemoveWhere (fun name -> used.Contains name) |> ignore

    /// <summary>
    /// The defined variables that the selection set of an operation does not use, following its fragment spreads.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Each fragment is followed once, even when it is part of a cycle, without recursion, and only while a variable is
    /// left to find. The variables a fragment uses itself are found once per document: walking the values of a fragment
    /// for every operation that spreads it is multiplicative in the number of operations and the size of the fragment.
    /// </para>
    /// <para>
    /// Collecting every variable a fragment uses for each operation that spreads it is multiplicative as well, so each
    /// fragment is only asked about the variables not found yet.
    /// </para>
    /// </remarks>
    let private getUnusedVariables
        (fragmentUsages : string -> struct (HashSet<string> * ResizeArray<string>) voption)
        (selectionSet : Selection list)
        (variableDefinitions : VariableDefinition list)
        =
        let unused = HashSet<string> (StringComparer.Ordinal)
        for definition in variableDefinitions do
            unused.Add definition.VariableName |> ignore
        let mutable slots = unused.Count
        let struct (used, spreads) = getOwnVariableUsages [] selectionSet
        removeUsed unused used
        let followedFragments = HashSet<string> (StringComparer.Ordinal)
        let pendingFragments = Stack<string> (spreads)
        while unused.Count > 0 && pendingFragments.Count > 0 do
            let name = pendingFragments.Pop ()
            if followedFragments.Add name then
                match fragmentUsages name with
                | ValueSome (struct (fragmentUsed, fragmentSpreads)) ->
                    // A name that is removed leaves its slot in the set, and enumerating the set passes the empty slots as well: those
                    // of all the variables that the operation uses itself, for every fragment. The set is therefore compacted once
                    // most of its slots are empty, which takes less time in total than removing the names did
                    if unused.Count < slots / 2 then
                        unused.TrimExcess ()
                        slots <- unused.Count
                    removeUsed unused fragmentUsed
                    for spread in fragmentSpreads do
                        pendingFragments.Push spread
                | ValueNone -> ()
        unused

    let internal validateAllVariablesUsed (ctx : ValidationContext) =
        let fragments =
            getFragmentDefinitions ctx.Document
            |> getFragmentsByName
        let ownUsagesOfFragments = Dictionary<string, struct (HashSet<string> * ResizeArray<string>)> (StringComparer.Ordinal)
        let fragmentUsages (name : string) =
            match ownUsagesOfFragments.TryGetValue name with
            | true, usages -> ValueSome usages
            | false, _ ->
                match fragments.TryGetValue name with
                | true, fragment ->
                    let usages = getOwnVariableUsages fragment.Directives fragment.SelectionSet
                    ownUsagesOfFragments.Add (name, usages)
                    ValueSome usages
                | false, _ -> ValueNone
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def ->
                match def.VariableDefinitions with
                // There is nothing to report, so the selections are not walked
                | [] -> Success
                | variableDefinitions ->
                    let unusedVariables = getUnusedVariables fragmentUsages def.SelectionSet variableDefinitions
                    variableDefinitions
                    |> ValidationResult.collect (fun varDef ->
                        let isUsed = not (unusedVariables.Contains varDef.VariableName)
                        match def.Name, isUsed with
                        | _, true -> Success
                        | ValueSome operationName, _ ->
                            AstError.AsResult
                                $"A variable '$%s{varDef.VariableName}' is not used in operation '%s{operationName}'. Every variable must be used."
                        | ValueNone, _ ->
                            AstError.AsResult $"A variable '$%s{varDef.VariableName}' is not used in operation. Every variable must be used."
                    )
            | _ -> Success)

    let rec private areTypesCompatible (variableTypeRef : IntrospectionTypeRef) (locationTypeRef : IntrospectionTypeRef) =
        if
            locationTypeRef.Kind = TypeKind.NON_NULL
            && locationTypeRef.OfType.IsSome
        then
            if variableTypeRef.Kind <> TypeKind.NON_NULL then
                false
            elif variableTypeRef.OfType.IsSome then
                areTypesCompatible variableTypeRef.OfType.Value locationTypeRef.OfType.Value
            else
                false
        elif
            variableTypeRef.Kind = TypeKind.NON_NULL
            && variableTypeRef.OfType.IsSome
        then
            areTypesCompatible variableTypeRef.OfType.Value locationTypeRef
        elif
            locationTypeRef.Kind = TypeKind.LIST
            && locationTypeRef.OfType.IsSome
        then
            if variableTypeRef.Kind <> TypeKind.LIST then
                false
            elif variableTypeRef.OfType.IsSome then
                areTypesCompatible variableTypeRef.OfType.Value locationTypeRef.OfType.Value
            else
                false
        elif variableTypeRef.Kind = TypeKind.LIST then
            false
        else
            variableTypeRef.Name = locationTypeRef.Name
            && variableTypeRef.Kind = locationTypeRef.Kind

    let private checkVariableUsageAllowedOnArguments
        (inputs : IntrospectionInputVal[])
        (varNamesAndTypeRefs : Map<string, VariableDefinition * IntrospectionTypeRef>)
        (path : FieldPath)
        (args : Argument list)
        =
        args
        |> ValidationResult.collect (fun arg ->
            match arg.Value with
            | VariableName varName ->
                match varNamesAndTypeRefs.TryFind (varName) with
                | Some (varDef, variableTypeRef) ->
                    // Built only when the usage is not allowed
                    let err () =
                        AstError.AsResult (
                            $"A variable '$%s{varName}' can not be used in its reference. The type of the variable definition is not compatible with the type of its reference.",
                            path
                        )
                    match inputs |> Array.vtryFind (fun x -> x.Name = arg.Name) with
                    | ValueSome input ->
                        let locationTypeRef = input.Type
                        if
                            locationTypeRef.Kind = TypeKind.NON_NULL
                            && locationTypeRef.OfType.IsSome
                            && variableTypeRef.Kind <> TypeKind.NON_NULL
                        then
                            let hasNonNullVariableDefaultValue = varDef.DefaultValue.IsSome
                            let hasLocationDefaultValue = input.DefaultValue.IsSome
                            if
                                not hasNonNullVariableDefaultValue
                                && not hasLocationDefaultValue
                            then
                                err ()
                            else
                                let nullableLocationType = locationTypeRef.OfType.Value
                                if not (areTypesCompatible variableTypeRef nullableLocationType) then
                                    err ()
                                else
                                    Success
                        elif not (areTypesCompatible variableTypeRef locationTypeRef) then
                            err ()
                        else
                            Success
                    | ValueNone -> Success
                | None -> Success
            | _ -> Success)

    let rec private checkVariableUsageAllowedOnSelection
        (directiveDefinitions : IntrospectionDirective[])
        (varNamesAndTypeRefs : Map<string, VariableDefinition * IntrospectionTypeRef>)
        (visitedFragments : string list)
        (selection : SelectionInfo)
        =
        match selection.FragmentSpreadName with
        | ValueSome spreadName when List.contains spreadName visitedFragments -> Success
        | _ ->
            let visitedFragments =
                match selection.FragmentSpreadName with
                | ValueSome _ -> selection.FragmentSpreadName.Value :: visitedFragments
                | ValueNone -> visitedFragments
            match selection.FieldType with
            | ValueSome _ ->
                let argumentsValid =
                    selection.Field.Arguments
                    |> checkVariableUsageAllowedOnArguments selection.InputValues varNamesAndTypeRefs selection.Path
                let selectionValid =
                    selection.SelectionSet
                    |> ValidationResult.collect (checkVariableUsageAllowedOnSelection directiveDefinitions varNamesAndTypeRefs visitedFragments)
                let directivesValid =
                    selection.Field.Directives
                    |> ValidationResult.collect (fun directive ->
                        match directiveDefinitions |> Array.vtryFind (fun definition -> definition.Name = directive.Name) with
                        | ValueSome definition ->
                            directive.Arguments
                            |> checkVariableUsageAllowedOnArguments definition.Args varNamesAndTypeRefs selection.Path
                        // A directive that the schema does not define is reported by its own rule
                        | ValueNone -> Success
                    )
                argumentsValid @@ selectionValid @@ directivesValid
            | ValueNone -> Success

    let internal validateVariableUsagesAllowed (ctx : ValidationContext) =
        ctx.OperationDefinitions
        |> ValidationResult.collect (fun def ->
            let varNamesAndTypeRefs =
                def.Definition.VariableDefinitions
                |> List.vchoose (fun varDef -> voption {
                    let! t = ctx.Schema.TryGetInputType (varDef.Type)
                    return varDef.VariableName, (varDef, t)
                })
                |> Map.ofList
            def.SelectionSet
            |> ValidationResult.collect (checkVariableUsageAllowedOnSelection ctx.Schema.Directives varNamesAndTypeRefs []))

    let private isIncrementalDirective (directive : Directive) = directive.Name = "defer" || directive.Name = "stream"

    /// <summary>
    /// An <c>@defer</c> or <c>@stream</c> disabled with a literal <c>if: false</c> is allowed anywhere, since it never applies.
    /// </summary>
    let private isDisabledIncrementalDirective (directive : Directive) =
        directive.Arguments
        |> List.exists (fun argument -> argument.Name = "if" && argument.Value = BooleanValue false)

    /// <summary>
    /// Adds the <c>@defer</c> and <c>@stream</c> directives used in the selection set to the usages, each with the (reversed)
    /// path of the selection carrying it; fragment spreads are followed only when asked to, so a fragment definition
    /// validated on its own is not counted twice.
    /// </summary>
    let rec private addIncrementalDirectiveUsages
        (usages : ResizeArray<struct (FieldPath * Directive)>)
        (fragments : IReadOnlyDictionary<string, FragmentDefinition>)
        (followSpreads : bool)
        (visitedFragments : string list)
        (path : FieldPath)
        (selectionSet : Selection list)
        : unit =
        for selection in selectionSet do
            // The path is needed for the directives of a field and for the selections under it only, and most fields have neither
            let selectionPath =
                match selection with
                | Field field when not (field.Directives.IsEmpty && field.SelectionSet.IsEmpty) -> box field.AliasOrName :: path
                | _ -> path
            for directive in selection.Directives do
                if isIncrementalDirective directive then
                    usages.Add (struct (selectionPath, directive))
            match selection with
            | Field field -> addIncrementalDirectiveUsages usages fragments followSpreads visitedFragments selectionPath field.SelectionSet
            | InlineFragment fragment ->
                addIncrementalDirectiveUsages usages fragments followSpreads visitedFragments path fragment.SelectionSet
            | FragmentSpread spread when followSpreads && not (visitedFragments |> List.contains spread.Name) ->
                match fragments.TryGetValue spread.Name with
                | true, fragment ->
                    addIncrementalDirectiveUsages usages fragments followSpreads (spread.Name :: visitedFragments) path fragment.SelectionSet
                | false, _ -> ()
            | FragmentSpread _ -> ()

    /// <summary>
    /// The <c>@defer</c> and <c>@stream</c> directives applied to the root fields of the selection set, through the
    /// fragments spread at its root, and to the fragments at its root themselves, which have an empty path.
    /// </summary>
    let rec private rootIncrementalDirectiveUsages
        (fragments : IReadOnlyDictionary<string, FragmentDefinition>)
        (visitedFragments : string list)
        (selectionSet : Selection list)
        : seq<struct (FieldPath * Directive)> =
        let usagesOf (directives : Directive list) (path : FieldPath) =
            directives
            |> Seq.filter isIncrementalDirective
            |> Seq.map (fun directive -> struct (path, directive))
        selectionSet
        |> Seq.collect (function
            | Field field -> usagesOf field.Directives [ box field.AliasOrName ]
            | InlineFragment fragment ->
                seq {
                    yield! usagesOf fragment.Directives []
                    yield! rootIncrementalDirectiveUsages fragments visitedFragments fragment.SelectionSet
                }
            | FragmentSpread spread when not (visitedFragments |> List.contains spread.Name) ->
                match fragments.TryGetValue spread.Name with
                | true, fragment ->
                    seq {
                        yield! usagesOf spread.Directives []
                        yield! rootIncrementalDirectiveUsages fragments (spread.Name :: visitedFragments) fragment.SelectionSet
                    }
                | false, _ -> usagesOf spread.Directives []
            | FragmentSpread spread -> usagesOf spread.Directives [])

    /// <summary>
    /// The <c>@stream</c> directive may only be applied to list fields
    /// (<see href="https://github.com/graphql/graphql-spec/pull/1110">Stream Directives Are Used On List Fields</see>).
    /// </summary>
    let internal validateStreamDirectiveOnListFields (ctx : ValidationContext) =
        let rec isList (typeRef : IntrospectionTypeRef) =
            match typeRef.Kind with
            | TypeKind.LIST -> true
            | TypeKind.NON_NULL -> typeRef.OfType |> ValueOption.exists isList
            | _ -> false
        onEverySelection ctx (fun selection ->
            if selection.Field.Directives |> List.exists (fun directive -> directive.Name = "stream") then
                match selection.FieldType with
                | ValueSome fieldType when isList fieldType -> Success
                | _ ->
                    AstError.AsResult (
                        $"Directive 'stream' on field '%s{selection.Field.Name}' of type '%s{selection.FragmentOrParentType.Name}' must be applied to a list field.",
                        selection.Path
                    )
            else
                Success)

    /// <summary>
    /// <c>@defer</c> and <c>@stream</c> are not allowed in subscription operations, unless disabled with <c>if: false</c>
    /// (<see href="https://github.com/graphql/graphql-spec/pull/1110">Defer And Stream Directives Are Used On Valid Operations</see>).
    /// </summary>
    let internal validateDeferStreamDirectivesOnValidOperations (ctx : ValidationContext) =
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def when def.OperationType = Subscription ->
                let usages = ResizeArray<struct (FieldPath * Directive)> ()
                addIncrementalDirectiveUsages usages ctx.InlinableFragments true [] [] def.SelectionSet
                usages
                |> Seq.filter (fun struct (_, directive) -> not (isDisabledIncrementalDirective directive))
                |> ValidationResult.collect (fun struct (path, directive) ->
                    AstError.AsResult (
                        $"Directive '%s{directive.Name}' is not allowed in a subscription operation. Disable it with `if: false` instead.",
                        path
                    ))
            | _ -> Success)

    /// <summary>
    /// <c>@defer</c> and <c>@stream</c> cannot be applied to the root fields of a mutation, which are executed serially,
    /// nor to the fragments selecting them, whose fields would otherwise be executed after the rest of the mutation and
    /// concurrently
    /// (<see href="https://github.com/graphql/graphql-spec/pull/1110">Defer And Stream Directives Are Used On Valid Root Field</see>).
    /// </summary>
    let internal validateDeferStreamDirectivesOnRootFields (ctx : ValidationContext) =
        let mutationTypeName =
            ctx.Schema.MutationType
            |> ValueOption.map _.Name
            |> ValueOption.defaultValue "Mutation"
        ctx.Document.Definitions
        |> ValidationResult.collect (function
            | OperationDefinition def when def.OperationType = Mutation ->
                rootIncrementalDirectiveUsages ctx.InlinableFragments [] def.SelectionSet
                |> Seq.filter (fun struct (_, directive) -> not (isDisabledIncrementalDirective directive))
                |> ValidationResult.collect (fun struct (path, directive) ->
                    match path with
                    // Only a fragment at the root has no path of its own
                    | [] ->
                        AstError.AsResult (
                            $"Directive '%s{directive.Name}' cannot be applied to a fragment selecting root fields of the mutation type '%s{mutationTypeName}'.",
                            path
                        )
                    | _ ->
                        AstError.AsResult (
                            $"Directive '%s{directive.Name}' cannot be applied to a root field of the mutation type '%s{mutationTypeName}'.",
                            path
                        ))
            | _ -> Success)

    /// <summary>
    /// The <c>label</c> of <c>@defer</c> and <c>@stream</c> must be a string literal, and unique within each operation,
    /// counting the fragments the operation spreads
    /// (<see href="https://github.com/graphql/graphql-spec/pull/1110">Defer And Stream Directive Labels Are Unique</see>).
    /// </summary>
    let internal validateDeferStreamDirectiveLabels (ctx : ValidationContext) =
        let labelOf (directive : Directive) =
            directive.Arguments
            |> List.vtryFind (fun argument -> argument.Name = "label")
            |> ValueOption.map _.Value
        // A variable label is rejected wherever it is written, a fragment definition included
        let literalErrors =
            let usages = ResizeArray<struct (FieldPath * Directive)> ()
            for def in ctx.Document.Definitions do
                addIncrementalDirectiveUsages usages ctx.InlinableFragments false [] [] def.SelectionSet
            usages
            |> ValidationResult.collect (fun struct (path, directive) ->
                match labelOf directive with
                | ValueSome (VariableName _) ->
                    AstError.AsResult ($"Argument 'label' of directive '%s{directive.Name}' must be a string literal, not a variable.", path)
                | _ -> Success)
        // Labels are unique per operation, over the fragments the operation reaches: two operations may reuse a label
        let uniquenessErrors =
            ctx.Document.Definitions
            |> ValidationResult.collect (function
                | OperationDefinition def ->
                    let seenLabels = HashSet<string> ()
                    let usages = ResizeArray<struct (FieldPath * Directive)> ()
                    addIncrementalDirectiveUsages usages ctx.InlinableFragments true [] [] def.SelectionSet
                    usages
                    |> ValidationResult.collect (fun struct (path, directive) ->
                        match labelOf directive with
                        | ValueSome (StringValue label) when not (seenLabels.Add label) ->
                            AstError.AsResult (
                                $"Label '%s{label}' of directive '%s{directive.Name}' is used more than once. Defer and stream labels must be unique in an operation.",
                                path
                            )
                        | _ -> Success)
                | _ -> Success)
        literalErrors @@ uniquenessErrors

    /// <summary>
    /// The rules, in the order they run. Each of them stops collecting errors once it has found more than
    /// <see cref="ErrorLimit"/> allows, the field selection merging rule included, which counts its errors itself.
    /// </summary>
    let private allValidations = [
        validateFragmentsMustNotFormCycles
        validateOperationNameUniqueness
        validateLoneAnonymousOperation
        validateSubscriptionSingleRootField
        validateSelectionFieldTypes
        (fun ctx -> validateFieldSelectionMergingWithin (ErrorLimit.current ()) ctx)
        validateLeafFieldSelections
        validateArgumentNames
        validateArgumentUniqueness
        validateRequiredArguments
        validateFragmentNameUniqueness
        validateFragmentTypeExistence
        validateFragmentsOnCompositeTypes
        validateFragmentsMustBeUsed
        validateFragmentSpreadTargetDefined
        validateFragmentSpreadIsPossible
        validateInputValues
        validateDirectivesDefined
        validateDirectivesAreInValidLocations
        validateUniqueDirectivesPerLocation
        validateStreamDirectiveOnListFields
        validateDeferStreamDirectivesOnValidOperations
        validateDeferStreamDirectivesOnRootFields
        validateDeferStreamDirectiveLabels
        validateVariableUniqueness
        validateVariablesAsInputTypes
        validateVariableDefaultValuesAreConstant
        validateVariablesUsesDefined
        validateAllVariablesUsed
        validateVariableUsagesAllowed
    ]

    /// <summary>
    /// Runs all validations against the document, unless the document exceeds the size limits,
    /// and stops once more than <paramref name="maxErrors"/> errors are found.
    /// </summary>
    /// <remarks>
    /// Like graphql-js, the result then holds the first <paramref name="maxErrors"/> errors followed by an error saying
    /// that validation was aborted.
    /// </remarks>
    let internal validateDocumentWithLimits
        (maxRecursiveSelections : int)
        (maxNestingDepth : int)
        (maxErrors : int)
        (schema : IntrospectionSchema)
        (ast : Document)
        =
        match checkDocumentLimits maxRecursiveSelections maxNestingDepth ast with
        | ValidationError _ as limitExceeded -> limitExceeded
        | Success ->
            let schemaInfo = SchemaInfo.FromIntrospectionSchema (schema)
            let context = getValidationContext schemaInfo ast
            // Both a rule and the collection of the errors of all the rules stop once more errors are found than are reported, so
            // that the thousands of errors that a small document can cause are not built, as in a field with many unknown
            // arguments selected by many fragment spreads
            use _ = ErrorLimit.within maxErrors
            match allValidations |> ValidationResult.collect (fun validate -> validate context) with
            | ValidationError errors when errors.Length > maxErrors ->
                ValidationError [
                    yield! List.take maxErrors errors
                    AstError.Create "Too many validation errors, error limit reached. Validation aborted."
                ]
            | result -> result

    /// Run all available Ast validations against the given Document and IntrospectionSchema
    let validateDocument (schema : IntrospectionSchema) (ast : Document) =
        validateDocumentWithLimits
            DocumentLimitsDefaults.MaxRecursiveSelections
            DocumentLimitsDefaults.MaxNestingDepth
            DocumentLimitsDefaults.MaxValidationErrors
            schema
            ast
