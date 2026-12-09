//! Token-complete concrete syntax and structured parser outcomes.
import @std.core.option (Option)
import @std.data.list (List)
import @stage1.source (ByteSpan)
import @stage1.lex.token (Token, TokenKind, LexDiagnostic)

/// Concrete grammar roles, independent of surface projection.
pub type NodeKind =
    Module
    | ImportDeclaration
    | ModulePath
    | ImportItem
    | SyntaxDeclaration
    | SyntaxCapture
    | SyntaxMatcherSequence
    | SyntaxMatcherGroup
    | SyntaxMatcherRepeat
    | SyntaxMatchedGroup
    | SyntaxMatchedRepeat
    | SyntaxMatchedIteration
    | TemplateBody
    | TemplateGeneratorClause
    | TemplateGenerator
    | TemplateGeneratorSeed
    | SyntaxInvocation
    | SyntaxInfixInvocation
    | DeclarationSyntaxInvocation
    | DeclarationFragment
    | SyntaxArgument
    | SyntaxCapturedArgument
    | SyntaxLastOperand
    | SyntaxCaptureArity(Int)
    | ForeignLibrary
    | ForeignMember
    | ForeignAbstractDeclaration
    | TypeDeclaration
    | IndexDeclaration
    | TraceLiteral
    | NewtypeDeclaration
    | DerivingClause
    | TypeParameters
    | TypeParameter
    | ConstructorDeclaration
    | InterfaceDeclaration
    | EffectDeclaration
    | InterfaceMethod
    | InterfaceLaw
    | WhereClause
    | InterfaceApplication
    | ImplementationDeclaration
    | ImplementationLawAssumption
    | LexicalEvidenceDeclaration
    | EquationalGlobal
    | ExternalInterface
    | LawDeclaration
    | LawProof
    | LawInstance
    | LawPremise
    | BlockAssumption
    | RequiresClause
    | EnsuresClause
    | PropositionAtom
    | PropositionLaw
    | PropositionAnd
    | PropositionOr
    | PropositionImplies
    | PropositionNot
    | PropositionForall
    | PropositionMatch
    | PropositionArm
    | FixedEffectContract
    | FixedEffectSlot
    | Equation
    | InlineOperationalGlobal
    | InlineOperationalHeader
    | Block
    | LocalBinding
    | RecursiveBindingGroup
    | RecursiveBindingMember
    | FunctionExpression
    | ScopeExpression
    | EffectRequest
    | EffectHandler
    | EffectMatch
    | MatchExpression
    | MatchArm
    | UnresolvedInfixExpression
    | EqualityExpression
    | AdditiveExpression
    | MultiplicativeExpression
    | ApplicationExpression
    | PrimaryExpression
    | ParenthesizedExpression
    | TupleExpression
    | SyntaxQuote
    | SyntaxEscape
    | TemplateSplice
    | EscapeCaptureRead
    | QuoteHole
    | Pattern
    | TuplePattern
    | ConstructorPattern
    | WildcardPattern
    | BooleanPattern
    | UnitPattern
    | Binder
    | TypedBinder
    | TypedPattern
    | Type
    | QualifiedType
    | ScopeSupport
    | SupportProjection
    | AuthorityContract
    | AuthorityStep
    | EffectRow
    | EffectInstance
    | Kind
    | ParenthesizedKind
    | AtomicType
    | ParenthesizedType
    | TupleType
    | QualifiedName
    | Error

pub node_kind_name : NodeKind -> String
node_kind_name kind = match kind {
    Module => "Module"
    ImportDeclaration => "ImportDeclaration"
    ModulePath => "ModulePath"
    ImportItem => "ImportItem"
    SyntaxDeclaration => "SyntaxDeclaration"
    SyntaxCapture => "SyntaxCapture"
    SyntaxMatcherSequence => "SyntaxMatcherSequence"
    SyntaxMatcherGroup => "SyntaxMatcherGroup"
    SyntaxMatcherRepeat => "SyntaxMatcherRepeat"
    SyntaxMatchedGroup => "SyntaxMatchedGroup"
    SyntaxMatchedRepeat => "SyntaxMatchedRepeat"
    SyntaxMatchedIteration => "SyntaxMatchedIteration"
    TemplateBody => "TemplateBody"
    TemplateGeneratorClause => "TemplateGeneratorClause"
    TemplateGenerator => "TemplateGenerator"
    TemplateGeneratorSeed => "TemplateGeneratorSeed"
    SyntaxInvocation => "SyntaxInvocation"
    SyntaxInfixInvocation => "SyntaxInfixInvocation"
    DeclarationSyntaxInvocation => "DeclarationSyntaxInvocation"
    DeclarationFragment => "DeclarationFragment"
    SyntaxArgument => "SyntaxArgument"
    SyntaxCapturedArgument => "SyntaxCapturedArgument"
    SyntaxLastOperand => "SyntaxLastOperand"
    SyntaxCaptureArity(_) => "SyntaxCaptureArity"
    ForeignLibrary => "ForeignLibrary"
    ForeignMember => "ForeignMember"
    ForeignAbstractDeclaration => "ForeignAbstractDeclaration"
    TypeDeclaration => "TypeDeclaration"
    IndexDeclaration => "IndexDeclaration"
    TraceLiteral => "TraceLiteral"
    NewtypeDeclaration => "NewtypeDeclaration"
    DerivingClause => "DerivingClause"
    TypeParameters => "TypeParameters"
    TypeParameter => "TypeParameter"
    ConstructorDeclaration => "ConstructorDeclaration"
    InterfaceDeclaration => "InterfaceDeclaration"
    EffectDeclaration => "EffectDeclaration"
    InterfaceMethod => "InterfaceMethod"
    InterfaceLaw => "InterfaceLaw"
    WhereClause => "WhereClause"
    InterfaceApplication => "InterfaceApplication"
    ImplementationDeclaration => "ImplementationDeclaration"
    ImplementationLawAssumption => "ImplementationLawAssumption"
    LexicalEvidenceDeclaration => "LexicalEvidenceDeclaration"
    EquationalGlobal => "EquationalGlobal"
    ExternalInterface => "ExternalInterface"
    LawDeclaration => "LawDeclaration"
    LawProof => "LawProof"
    LawInstance => "LawInstance"
    LawPremise => "LawPremise"
    BlockAssumption => "BlockAssumption"
    RequiresClause => "RequiresClause"
    EnsuresClause => "EnsuresClause"
    PropositionAtom => "PropositionAtom"
    PropositionLaw => "PropositionLaw"
    PropositionAnd => "PropositionAnd"
    PropositionOr => "PropositionOr"
    PropositionImplies => "PropositionImplies"
    PropositionNot => "PropositionNot"
    PropositionForall => "PropositionForall"
    PropositionMatch => "PropositionMatch"
    PropositionArm => "PropositionArm"
    FixedEffectContract => "FixedEffectContract"
    FixedEffectSlot => "FixedEffectSlot"
    Equation => "Equation"
    InlineOperationalGlobal => "InlineOperationalGlobal"
    InlineOperationalHeader => "InlineOperationalHeader"
    Block => "Block"
    LocalBinding => "LocalBinding"
    RecursiveBindingGroup => "RecursiveBindingGroup"
    RecursiveBindingMember => "RecursiveBindingMember"
    FunctionExpression => "FunctionExpression"
    ScopeExpression => "ScopeExpression"
    EffectRequest => "EffectRequest"
    EffectHandler => "EffectHandler"
    EffectMatch => "EffectMatch"
    MatchExpression => "MatchExpression"
    MatchArm => "MatchArm"
    UnresolvedInfixExpression => "UnresolvedInfixExpression"
    EqualityExpression => "EqualityExpression"
    AdditiveExpression => "AdditiveExpression"
    MultiplicativeExpression => "MultiplicativeExpression"
    ApplicationExpression => "ApplicationExpression"
    PrimaryExpression => "PrimaryExpression"
    ParenthesizedExpression => "ParenthesizedExpression"
    TupleExpression => "TupleExpression"
    SyntaxQuote => "SyntaxQuote"
    SyntaxEscape => "SyntaxEscape"
    TemplateSplice => "TemplateSplice"
    EscapeCaptureRead => "EscapeCaptureRead"
    QuoteHole => "QuoteHole"
    Pattern => "Pattern"
    TuplePattern => "TuplePattern"
    ConstructorPattern => "ConstructorPattern"
    WildcardPattern => "WildcardPattern"
    BooleanPattern => "BooleanPattern"
    UnitPattern => "UnitPattern"
    Binder => "Binder"
    TypedBinder => "TypedBinder"
    TypedPattern => "TypedPattern"
    Type => "Type"
    QualifiedType => "QualifiedType"
    ScopeSupport => "ScopeSupport"
    SupportProjection => "SupportProjection"
    AuthorityContract => "AuthorityContract"
    AuthorityStep => "AuthorityStep"
    EffectRow => "EffectRow"
    EffectInstance => "EffectInstance"
    Kind => "Kind"
    ParenthesizedKind => "ParenthesizedKind"
    AtomicType => "AtomicType"
    ParenthesizedType => "ParenthesizedType"
    TupleType => "TupleType"
    QualifiedName => "QualifiedName"
    Error => "Error"
}

/// Required grammar form retained at its recovery point.
pub type ExpectedForm =
    ExpectExpression
    | ExpectOperand
    | ExpectIdentifier
    | ExpectType
    | ExpectEffectRow
    | ExpectKind
    | ExpectPattern
    | ExpectInterfaceParameter
    | ExpectInterfaceMethod
    | ExpectInterfaceApplication
    | ExpectImplementationMethod
    | ExpectComma
    | ExpectLeftParen
    | ExpectRightParen
    | ExpectLeftBrace
    | ExpectRightBrace
    | ExpectGreater
    | ExpectColon
    | ExpectEqual
    | ExpectArrow
    | ExpectFatArrow
    | ExpectLineEnd
    | ExpectEndOfFile

pub expected_name : ExpectedForm -> String
expected_name expected = match expected {
    ExpectExpression => "Expression"
    ExpectOperand => "Operand"
    ExpectIdentifier => "Identifier"
    ExpectType => "Type"
    ExpectEffectRow => "EffectRow"
    ExpectKind => "Kind"
    ExpectPattern => "Pattern"
    ExpectInterfaceParameter => "InterfaceParameter"
    ExpectInterfaceMethod => "InterfaceMethod"
    ExpectInterfaceApplication => "InterfaceApplication"
    ExpectImplementationMethod => "ImplementationMethod"
    ExpectComma => "Comma"
    ExpectLeftParen => "LeftParen"
    ExpectRightParen => "RightParen"
    ExpectLeftBrace => "LeftBrace"
    ExpectRightBrace => "RightBrace"
    ExpectGreater => "Greater"
    ExpectColon => "Colon"
    ExpectEqual => "Equal"
    ExpectArrow => "Arrow"
    ExpectFatArrow => "FatArrow"
    ExpectLineEnd => "LineEnd"
    ExpectEndOfFile => "EndOfFile"
}

/// A parse failure, with stable reason and exact primary span.
pub type ParseDiagnostic = ParseDiagnostic(String, ByteSpan, Option<ExpectedForm>, Option<TokenKind>, List<ByteSpan>, List<ParseContext>)

/// The owning grammar boundary at which parsing resumed.
pub type ParseContext = Synchronization(String, ByteSpan)

/// Implementation limits are separate from source syntax errors.
pub type ResourceFailure = StructuralDepth(Int)
    | SyntaxWork(Int)

pub type ConcreteElement =
    Node(ConcreteNode)
    | TokenIndex(Int)
    | Missing(ExpectedForm, ByteSpan)
    | ErrorElement(String)

pub type ConcreteNode = ConcreteNode(NodeKind, List<ConcreteElement>)

/// Source-ordered construction boundary shared by grammar and CST builder.
pub type Event = Start(NodeKind)
    | Finish
    | Retain(Int)
    | Absent(ExpectedForm, ByteSpan)
    | Failed(String)

/// Complete parser result. Token indices refer to the unchanged lexer stream.
pub type Parsed = Parsed(List<Token>, List<LexDiagnostic>, List<ParseDiagnostic>, Option<ResourceFailure>, Option<ConcreteNode>)
