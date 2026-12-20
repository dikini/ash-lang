//! Recovery-free spanned surface AST with provenance and syntax-context hooks.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.lex.token (TokenKind)

/// Compiler-issued hygiene and syntax-lookup context, with independent diagnostic source origin.
pub type SyntaxContext =
    SourceContext
    | CallerContext(Option<(Int, ByteSpan)>)
    | DefinitionContext(Int, Int, Option<(Int, ByteSpan)>)
    | FreshContext(Int, Option<(Int, ByteSpan)>)

pub context_diagnostic_origin : SyntaxContext -> Option<(Int, ByteSpan)>
context_diagnostic_origin ctx = match ctx {
    SourceContext => None
    CallerContext(origin) => origin
    DefinitionContext(_, _, origin) => origin
    FreshContext(_, origin) => origin
}

pub context_with_origin : (SyntaxContext, Option<(Int, ByteSpan)>) -> SyntaxContext
context_with_origin (ctx, origin) = match ctx {
    SourceContext => match origin {
        None => SourceContext
        Some(_) => CallerContext(origin)
    }
    CallerContext(_) => CallerContext(origin)
    DefinitionContext(owner, mark, _) => DefinitionContext(owner, mark, origin)
    FreshContext(mark, _) => FreshContext(mark, origin)
}

pub same_syntax_context : (SyntaxContext, SyntaxContext) -> Bool
same_syntax_context (left, right) = match left {
    SourceContext => is_caller_syntax_context(right)
    CallerContext(_) => is_caller_syntax_context(right)
    DefinitionContext(owner, mark, _) => match right {
        DefinitionContext(other_owner, other_mark, _) => match I.equal((owner, other_owner)) {
            true => I.equal((mark, other_mark))
            false => false
        }
        _ => false
    }
    FreshContext(mark, _) => match right {
        FreshContext(other_mark, _) => I.equal((mark, other_mark))
        _ => false
    }
}

is_caller_syntax_context : SyntaxContext -> Bool
is_caller_syntax_context ctx = match ctx {
    SourceContext => true
    CallerContext(_) => true
    _ => false
}

/// A source-spanned identifier carrying its lexical/syntax context.
pub type SpannedName = SpannedName(String, ByteSpan, SyntaxContext)

/// Unqualified or module-qualified name occurrence preserving provenance.
pub type NameRef =
    Unqualified(SpannedName)
    | Qualified(SpannedName, SpannedName, ByteSpan)

/// Declaration publication mode.
pub type Visibility =
    Private
    | Public
    | PublicOpaque

/// Complete surface module after recovery-rejecting CST projection.
pub type SurfaceModule = SurfaceModule(ModuleHeader, List<Decl>, ByteSpan)

/// Fixed import header discovered prior to body parsing and expansion.
pub type ModuleHeader = ModuleHeader(Option<ByteSpan>, List<ImportDecl>)

/// Module path in an `import` or `pub import` declaration.
pub type ModulePath =
    RelativePath(List<SpannedName>, ByteSpan)
    | AbsolutePath(SpannedName, List<SpannedName>, ByteSpan)

/// Import selection channel.
pub type ImportForm =
    CompleteImport(SpannedName)
    | TargetedImport(List<ImportItem>)

/// One item inside a targeted import list.
pub type ImportItem =
    ImportName(SpannedName, Option<SpannedName>, ByteSpan)
    | ImportImpl(SpannedName, ByteSpan)
    | ImportSyntax(SpannedName, Option<SpannedName>, ByteSpan)

/// One `import` or `pub import` declaration.
pub type ImportDecl = ImportDecl(Bool, ModulePath, ImportForm, ByteSpan)

/// Kind expressions on type parameters.
pub type KindExpr =
    KindType(ByteSpan)
    | KindEffectRow(ByteSpan)
    | KindScope(ByteSpan)
    | KindNamed(SpannedName)
    | KindArrow(KindExpr, KindExpr, ByteSpan)

/// A written type parameter with optional kind annotation.
pub type TypeParam = TypeParam(SpannedName, Option<KindExpr>, ByteSpan)

/// Built-in primitive value types.
pub type PrimitiveType =
    PrimInt
    | PrimBool
    | PrimUnit
    | PrimString
    | PrimBytes

/// An effect instance `E<T1, ...>` in a row, request, or contract.
pub type EffectInstance = EffectInstance(NameRef, List<TypeExpr>, ByteSpan)

/// An effect row `{ E1, E2 | tail }`.
pub type EffectRow = EffectRow(List<EffectInstance>, Option<SpannedName>, ByteSpan)

/// One support bound inside a `support { ... }` qualification.
pub type SupportBound =
    SupportScope(NameRef, ByteSpan)
    | SupportProjection(SpannedName, ByteSpan)

/// One step inside an authority contract `{ E : S1 -> S2 }`.
pub type AuthorityStep = AuthorityStep(NameRef, SpannedName, SpannedName, ByteSpan)

/// An interface application `Eq<A, B>` in constraints, impl heads, or `with`.
pub type InterfaceApp = InterfaceApp(NameRef, List<TypeExpr>, ByteSpan)

/// Value usage permission qualifier on nominal declarations and qualified types.
pub type UsageQualifier =
    UsageUnrestricted
    | UsageAffine
    | UsageLinear

/// Surface type expressions.
pub type TypeExpr =
    TypePrimitive(PrimitiveType, ByteSpan)
    | TypeNamed(NameRef, List<TypeExpr>, ByteSpan)
    | TypeTuple(List<TypeExpr>, ByteSpan)
    | TypeFunction(TypeExpr, TypeExpr, Option<EffectRow>, ByteSpan)
    | TypeQualified(List<InterfaceApp>, TypeExpr, ByteSpan)
    | TypeUsage(UsageQualifier, TypeExpr, ByteSpan)
    | TypeSupport(List<SupportBound>, TypeExpr, ByteSpan)
    | TypeAuthority(List<AuthorityStep>, TypeExpr, ByteSpan)
    | TypeTrace(List<NameRef>, ByteSpan)
    | TypeTraceConcat(List<TypeExpr>, ByteSpan)
    | TypeDimensionOne(ByteSpan)
    | TypeDimensionProduct(List<(Bool, TypeExpr)>, ByteSpan)

/// Surface patterns.
pub type Pattern =
    PatWildcard(ByteSpan)
    | PatBool(Bool, ByteSpan)
    | PatUnit(ByteSpan)
    | PatVar(SpannedName)
    | PatConstructor(NameRef, List<Pattern>, ByteSpan)
    | PatTuple(List<Pattern>, ByteSpan)
    | PatTyped(Pattern, TypeExpr, ByteSpan)

/// Fixed infix operator symbols in the surface grammar.
pub type InfixOp =
    OpAdd
    | OpMul
    | OpDiv
    | OpEq
    | OpTripleBang
    | OpPipeForward

/// One token retained inside a syntax template or quotation.
pub type SurfaceToken = SurfaceToken(TokenKind, ByteSpan, SyntaxContext)

/// An argument captured by a syntax invocation.
pub type SyntaxArg =
    SyntaxArgExpr(Expr, ByteSpan)
    | SyntaxArgIdent(SpannedName)
    | SyntaxArgType(TypeExpr, ByteSpan)
    | SyntaxArgPattern(Pattern, ByteSpan)
    | SyntaxArgDecl(List<SurfaceToken>, ByteSpan)
    | SyntaxArgTokens(List<SurfaceToken>, ByteSpan)
    | SyntaxArgCaptured(SyntaxArg, List<SurfaceToken>, ByteSpan)
    | SyntaxArgRepeated(List<SyntaxArg>, ByteSpan)

/// One arm of a `match` expression.
pub type MatchArm = MatchArm(Pattern, Expr, ByteSpan)

/// One `matching (I.op : T)` predicate on an effect handler expression.
pub type EffectMatchPred = EffectMatchPred(NameRef, SpannedName, Option<TypeExpr>, ByteSpan)

/// One member of a `let rec ... and ...` group.
pub type RecBinding = RecBinding(SpannedName, Option<TypeExpr>, Expr, ByteSpan)

/// One statement inside a block before its result expression.
pub type BlockItem =
    BlockLet(Pattern, Option<TypeExpr>, Expr, ByteSpan)
    | BlockLetRec(List<RecBinding>, ByteSpan)
    | BlockNewtype(SpannedName, List<TypeParam>, SpannedName, TypeExpr, ByteSpan)
    | BlockLexicalEvidence(InterfaceApp, List<Equation>, ByteSpan)
    | BlockAssume(Proposition, ByteSpan)

/// Surface expressions.
pub type QuotePart =
    QuoteLiteral(List<SurfaceToken>)
    | QuoteSplice(Expr)

pub type Expr =
    ExprInt(String, ByteSpan)
    | ExprFloat(String, ByteSpan)
    | ExprString(String, ByteSpan)
    | ExprBool(Bool, ByteSpan)
    | ExprUnit(ByteSpan)
    | ExprVar(NameRef)
    | ExprHole(SpannedName, ByteSpan)
    | ExprTuple(List<Expr>, ByteSpan)
    | ExprParen(Expr, ByteSpan)
    | ExprApp(Expr, Expr, ByteSpan)
    | ExprInfix(InfixOp, Expr, Expr, ByteSpan, SyntaxContext)
    | ExprSyntaxInfix(InfixOp, SyntaxArg, SyntaxArg, ByteSpan, SyntaxContext)
    | ExprLambda(List<Pattern>, Option<TypeExpr>, Expr, ByteSpan)
    | ExprBlock(List<BlockItem>, Expr, ByteSpan)
    | ExprMatch(Expr, List<MatchArm>, ByteSpan)
    | ExprScope(SpannedName, Expr, ByteSpan)
    | ExprEffectRequest(EffectInstance, SpannedName, Option<Expr>, ByteSpan)
    | ExprEffectHandler(List<EffectInstance>, List<EffectMatchPred>, Bool, Expr, Expr, ByteSpan)
    | ExprSyntaxQuote(List<QuotePart>, ByteSpan)
    | ExprSyntaxInvocation(SpannedName, List<SyntaxArg>, ByteSpan)

/// A typed logical binder `(x : T)`.
pub type TypedBinder = TypedBinder(SpannedName, TypeExpr, ByteSpan)

/// A law specialization `Law<T>(e1, e2)`.
pub type LawInstance = LawInstance(NameRef, List<TypeExpr>, List<Expr>, ByteSpan)

/// One arm of a logical `match` proposition.
pub type PropArm = PropArm(Pattern, Proposition, ByteSpan)

/// Comparison operator inside a logical proposition atom (`=`, `<`, `<=`).
pub type PropCmpOp =
    CmpEq
    | CmpLt
    | CmpLe

/// Surface propositions for contracts, laws, and block assumptions.
pub type Proposition =
    PropAtom(Expr, ByteSpan)
    | PropCompare(PropCmpOp, Expr, Expr, ByteSpan)
    | PropLaw(LawInstance, ByteSpan)
    | PropAnd(Proposition, Proposition, ByteSpan)
    | PropOr(Proposition, Proposition, ByteSpan)
    | PropImplies(Proposition, Proposition, ByteSpan)
    | PropNot(Proposition, ByteSpan)
    | PropForall(List<TypedBinder>, Proposition, ByteSpan)
    | PropMatch(Expr, List<PropArm>, ByteSpan)

/// One fixed-effect contract slot `E : T`.
pub type FixedEffectSlot = FixedEffectSlot(EffectInstance, TypeExpr, ByteSpan)

/// Callable contract clauses (`requires`, `ensures` with optional `by unsafe assume`, `using (...) answering ...`).
pub type Contract = Contract(Option<Proposition>, Option<(Proposition, Bool)>, List<FixedEffectSlot>, Option<TypeExpr>)

/// One equational clause `name pat1 ... = expr`.
pub type Equation = Equation(SpannedName, List<Pattern>, Expr, ByteSpan)

/// Constructor declaration inside `type`.
pub type ConstructorDecl = ConstructorDecl(SpannedName, Option<TypeExpr>, ByteSpan)

/// Method declaration inside `interface`.
pub type InterfaceMethod = InterfaceMethod(SpannedName, List<TypeParam>, Bool, TypeExpr, ByteSpan)

/// Operation declaration inside `effect`.
pub type EffectOperation = EffectOperation(SpannedName, TypeExpr, ByteSpan)

/// Optional `handler<H, A> uses I<...>` clause on an interface-backed effect.
pub type EffectHandlerSpec = EffectHandlerSpec(SpannedName, SpannedName, InterfaceApp, ByteSpan)

/// One member inside a `foreign library` declaration.
pub type ForeignMember =
    ForeignProfile(String, ByteSpan)
    | ForeignSymbol(SpannedName, List<TypeParam>, TypeExpr, String, Option<SpannedName>, ByteSpan)

/// Presentation provenance for global function definitions.
pub type GlobalPresentation =
    EquationalPresentation
    | InlineOperationalPresentation

/// Syntax declaration style.
pub type SyntaxStyle =
    SyntaxPrefix
    | SyntaxInfix(InfixOp)
    | SyntaxSuffix
    | SyntaxOperandFirst
    | SyntaxDeclarationStyle
    | SyntaxDeriveStyle

/// Capture category in a syntax matcher.
pub type SyntaxCaptureCategory =
    CaptureIdent
    | CaptureExpr
    | CaptureType
    | CaptureBlock
    | CapturePattern
    | CaptureDeclaration

/// One element of a restricted syntax matcher.
pub type SyntaxMatcherPart =
    MatcherLiteral(TokenKind, ByteSpan)
    | MatcherCapture(SpannedName, SyntaxCaptureCategory, ByteSpan)
    | MatcherGroup(List<SyntaxMatcherPart>, ByteSpan)
    | MatcherRepeat(List<SyntaxMatcherPart>, Option<TokenKind>, Bool, ByteSpan)
    | MatcherOptional(List<SyntaxMatcherPart>, ByteSpan)

/// Right-hand side of a `syntax` declaration.
pub type SyntaxRhs =
    SyntaxTemplate(List<SurfaceToken>, ByteSpan)
    | SyntaxTransformer(SpannedName, ByteSpan)

/// Top-level module declarations in interleaved source order.
pub type Decl =
    DeclType(Visibility, UsageQualifier, SpannedName, List<TypeParam>, List<ConstructorDecl>, List<SpannedName>, ByteSpan)
    | DeclNewtype(Visibility, UsageQualifier, SpannedName, List<TypeParam>, SpannedName, TypeExpr, List<SpannedName>, ByteSpan)
    | DeclDeriving(Decl, List<SurfaceToken>, List<SpannedName>, ByteSpan)
    | DeclInterface(Visibility, SpannedName, List<TypeParam>, Option<(List<SpannedName>, List<SpannedName>)>, List<InterfaceApp>, List<InterfaceMethod>, List<LawInstance>, ByteSpan)
    | DeclEffect(Visibility, SpannedName, List<TypeParam>, List<EffectOperation>, Option<EffectHandlerSpec>, ByteSpan)
    | DeclImpl(Visibility, List<TypeParam>, Bool, InterfaceApp, List<InterfaceApp>, List<Equation>, List<LawInstance>, ByteSpan)
    | DeclGlobal(Visibility, GlobalPresentation, SpannedName, List<TypeParam>, Bool, TypeExpr, List<InterfaceApp>, Contract, List<Equation>, ByteSpan)
    | DeclForeignLibrary(Visibility, SpannedName, List<ForeignMember>, ByteSpan)
    | DeclForeignAbstract(Visibility, UsageQualifier, SpannedName, List<TypeParam>, TypeExpr, ByteSpan)
    | DeclIndex(Visibility, SpannedName, Bool, ByteSpan)
    | DeclLaw(Visibility, SpannedName, List<TypeParam>, List<TypedBinder>, Proposition, ByteSpan)
    | DeclLawProof(Visibility, SpannedName, Bool, LawInstance, List<SpannedName>, ByteSpan)
    | DeclSyntax(Visibility, SyntaxStyle, SpannedName, List<SyntaxMatcherPart>, SyntaxRhs, ByteSpan)
    | DeclSyntaxInvocation(SpannedName, List<SyntaxArg>, ByteSpan)
