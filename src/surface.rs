//! Recovery-free, source-spanned syntax passed from parsing to resolution.

use std::sync::Arc;

use crate::{integer::Integer, lexer::TokenKind, source::Span};

mod foreign;
pub use foreign::{
    SurfaceForeignLibrary, SurfaceForeignMember, SurfaceForeignProfile, SurfaceForeignString,
    SurfaceForeignSymbol,
};

/// One parsed Ash module source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceModule {
    /// Imports in source order.
    pub imports: Vec<SurfaceImport>,
    /// Public syntax declarations in source order.
    pub syntax_declarations: Vec<SurfaceSyntaxDeclaration>,
    /// Cross-family declaration order using category-local indices.
    pub declaration_order: Vec<SurfaceDeclarationIndex>,
    /// Passive source-authored foreign libraries in source order.
    pub foreign_libraries: Vec<SurfaceForeignLibrary>,
    /// Nominal type declarations in source order.
    pub type_declarations: Vec<SurfaceTypeDeclaration>,
    /// Interface declarations in source order.
    pub interfaces: Vec<SurfaceInterfaceDeclaration>,
    /// Effect declarations in source order.
    pub effects: Vec<SurfaceEffectDeclaration>,
    /// Implementation declarations in source order.
    pub implementations: Vec<SurfaceImplementation>,
    /// Experimental source resource assemblies in source order.
    pub resources: Vec<SurfaceResourceDefinition>,
    /// Product source resource declarations, distinct from experimental assemblies.

    /// Global definitions in source order.
    pub definitions: Vec<SurfaceDefinition>,
    /// The complete accepted source span.
    pub span: Span,
}

/// A source syntax declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceSyntaxDeclaration {
    /// The syntactic position in which the definition can be invoked.
    pub category: SurfaceSyntaxCategory,
    /// The exported syntax spelling.
    pub name: SurfaceName,
    /// The literal and capture sequence after the syntax name.
    pub matcher: Vec<SurfaceSyntaxMatcherPart>,
    /// The template or checked Ash transformer selected by this declaration.
    pub implementation: SurfaceSyntaxImplementation,
    /// The template's original structured syntax, retained for instantiation.
    pub(crate) template_contents: Option<Arc<[crate::syntax::MacroOutputNode]>>,
    /// Original lexical reads for each defining-module escape computation.
    pub(crate) template_escapes: Option<Arc<[SurfaceTemplateEscape]>>,
    /// State bindings attached to the whole template, in source order.
    pub(crate) generators: Option<Arc<[SurfaceTemplateGenerator]>>,
    /// Whether the template contains quote or escape syntax, for budget routing.
    pub(crate) contains_quote_or_escape: bool,
    /// Whether the template or one of its repetitions owns generators.
    pub(crate) contains_generators: bool,
    /// The complete declaration span.
    pub span: Span,
}

/// One defining-module escape and its source-ordered distinct capture reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SurfaceTemplateEscape {
    pub(crate) adapter: SurfaceName,
    pub(crate) reads: Arc<[SurfaceName]>,
}

/// One generator's original seed and definition-context step reference.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct SurfaceTemplateGenerator {
    pub(crate) name: SurfaceName,
    pub(crate) seed: SurfaceExpr,
    /// The defining source packet for ordinary seed instantiation.
    pub(crate) seed_contents: Arc<[crate::syntax::MacroOutputNode]>,
    pub(crate) step: SurfaceReference,
    pub(crate) span: Span,
}

/// A source syntax definition's output category.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceSyntaxCategory {
    /// An expression syntax definition.
    Expression,
    /// A top-level declaration syntax definition.
    Declaration,
    /// A derive syntax definition producing top-level declarations.
    Derive,
}

/// The source implementation of a syntax declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceSyntaxImplementation {
    /// A template with capture splices.
    Template,
    /// An ordinary global in the defining module.
    Transformer(SurfaceName),
}

/// One part of a syntax matcher.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceSyntaxMatcherPart {
    /// A literal token, matched by kind and source spelling.
    Literal { kind: TokenKind, spelling: String },
    /// A named syntax capture.
    Capture {
        name: SurfaceName,
        kind: SurfaceSyntaxCaptureKind,
    },
    /// A group or repetition with shared immutable contents.
    Container(Arc<SurfaceMatcherContainer>),
    /// A logical line end inside a braced matcher group.
    LineEnd,
}

/// One immutable group or repetition in a declaration matcher.
#[derive(Debug, Eq, PartialEq)]
pub struct SurfaceMatcherContainer {
    pub(crate) kind: SurfaceMatcherContainerKind,
    pub(crate) body: Vec<SurfaceSyntaxMatcherPart>,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum SurfaceMatcherContainerKind {
    Group {
        braces: bool,
    },
    Repeat {
        one_or_more: bool,
        separator: Option<(TokenKind, String)>,
    },
}

/// A capture admitted by a syntax matcher.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceSyntaxCaptureKind {
    /// An unexpanded expression fragment.
    Expression,
    /// One identifier.
    Identifier,
    /// A complete type fragment.
    Type,
    /// A complete pattern fragment.
    Pattern,
    /// One complete ordinary module declaration.
    Declaration,
}

/// One source declaration's category and category-local position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceDeclarationIndex {
    /// A passive foreign-library declaration.
    ForeignLibrary(usize),
    /// An experimental source resource assembly.
    Resource(usize),

    /// A nominal type declaration.
    Type(usize),
    /// An interface declaration.
    Interface(usize),
    /// An effect declaration.
    Effect(usize),
    /// A global definition.
    Global(usize),
    /// An implementation declaration.
    Implementation(usize),
}

/// One source import declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceImport {
    /// Whether this targeted import re-exports its selected channels.
    pub public: bool,
    /// The relative or named-root module path.
    pub path: SurfaceModulePath,
    /// The qualified alias or targeted name and implementation channels selected by the import.
    pub selection: SurfaceImportSelection,
    /// The complete import declaration span.
    pub span: Span,
}

/// A source module path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceModulePath {
    /// A path resolved from the importing module's directory.
    Relative(Vec<SurfaceName>),
    /// A path resolved from a configured named root.
    Absolute {
        /// The configured root name, excluding the leading `@`.
        root: SurfaceName,
        /// The nonempty path beneath the named root.
        segments: Vec<SurfaceName>,
    },
}

/// The channels selected from an import dependency.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceImportSelection {
    /// The dependency's public namespaces under one module alias.
    Qualified {
        /// The local module alias.
        alias: SurfaceName,
    },
    /// Independent selected public name and implementation channels without module qualification.
    Targeted(Vec<SurfaceImportItem>),
}

/// One selected import channel.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceImportItem {
    /// A selected public syntax declaration and its optional alias.
    Syntax {
        /// The dependency's public syntax spelling.
        name: SurfaceName,
        /// The replacement local spelling, when present.
        alias: Option<SurfaceName>,
        /// The complete selector item span.
        span: Span,
    },
    /// A source spelling selected from the dependency's public namespaces.
    Name {
        /// The selected dependency spelling bound in the importing source.
        name: SurfaceName,
        /// The replacement local spelling, when present.
        alias: Option<SurfaceName>,
        /// The complete selector item span.
        span: Span,
    },
    /// Public implementations selected by one dependency interface spelling.
    Implementation {
        /// The dependency interface spelling; this channel binds no source name and controls
        /// implementation availability.
        interface: SurfaceName,
        /// The complete selector item span.
        span: Span,
    },
}

/// Source visibility for one nominal type declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceTypeVisibility {
    /// Neither the nominal name nor its constructors are exported.
    Private,
    /// The nominal name is exported, but its constructors are hidden.
    PublicOpaque,
    /// The nominal name and its complete constructor set are exported.
    PublicTransparent,
}

/// The source declaration kind for one nominal type declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceNominalDeclarationKind {
    /// An ordinary allocating nominal data declaration.
    Data,
    /// A representation-preserving nominal declaration.
    Newtype,
    /// A constructorless native nominal with authenticated representation erasure.
    ForeignAbstract,
}

/// One source nominal type declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceTypeDeclaration {
    /// Whether this declaration is ordinary data or a representation-preserving newtype.
    pub declaration_kind: SurfaceNominalDeclarationKind,
    /// Structural permissions of the defining nominal declaration.
    pub usage: crate::types::ValueUsage,
    /// The declaration's module export mode.
    pub visibility: SurfaceTypeVisibility,
    /// The declared type spelling.
    pub name: SurfaceName,
    /// Ordered type parameters.
    pub parameters: Vec<SurfaceTypeParameter>,
    /// Its constructor list, empty only for a foreign-abstract declaration.
    pub constructors: Vec<SurfaceConstructorDeclaration>,
    /// The erasure/support contract of a foreign-abstract declaration, never an Ash constructor.
    pub foreign_representation: Option<SurfaceType>,
    /// The complete declaration span.
    pub span: Span,
    pub(crate) generated_parameters: Option<Arc<crate::parser::ParsedParameterOrder>>,
}

/// One source constructor declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceConstructorDeclaration {
    /// The constructor spelling.
    pub name: SurfaceName,
    /// Zero or more syntactic fields.
    pub fields: Vec<SurfaceType>,
    /// The complete constructor span.
    pub span: Span,
}

/// One method-only interface declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceInterfaceDeclaration {
    /// Whether the interface and its methods are exported.
    pub public: bool,
    /// The declared interface spelling.
    pub name: SurfaceName,
    /// The interface's nonempty ordered type parameters.
    pub parameters: Box<[SurfaceTypeParameter]>,
    /// The optional source determination edge.
    pub determination: Option<SurfaceInterfaceDetermination>,
    /// The nonempty ordered method signatures.
    pub methods: Vec<SurfaceInterfaceMethod>,
    /// The complete interface declaration span.
    pub span: Span,
}

/// One optional source determination edge on an interface declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceInterfaceDetermination {
    /// The determinant side before `->`.
    pub determinant: SurfaceDeterminationSide,
    /// The dependent side after `->`.
    pub dependent: SurfaceDeterminationSide,
    /// The complete `where` determination span.
    pub span: Span,
}

/// One nonempty source-ordered side of an interface determination.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceDeterminationSide {
    /// Interface-parameter names in written order.
    pub parameters: Box<[SurfaceName]>,
    /// The complete side span, including parentheses when present.
    pub span: Span,
}

/// One signature-only interface method declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceInterfaceMethod {
    /// The file-wide method spelling.
    pub name: SurfaceName,
    /// The optional explicit ordered method-local type parameters.
    pub type_parameters: Option<Vec<SurfaceTypeParameter>>,
    /// The declared source value type.
    pub annotation: SurfaceType,
    /// The complete method signature span.
    pub span: Span,
}

/// One module-owned effect API declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceEffectDeclaration {
    /// Whether the complete effect API is exported.
    pub public: bool,
    /// The declared effect spelling.
    pub name: SurfaceName,
    /// Ordered ordinary type parameters.
    pub parameters: Vec<SurfaceTypeParameter>,
    /// Operations in declaration order; parsed APIs are nonempty.
    /// The sealed compiler-synthesized NativeHost builtin is the sole empty API.
    pub operations: Vec<SurfaceEffectOperation>,
    /// The complete declaration span.
    pub span: Span,
}

/// One signature-only operation local to its owning effect.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceEffectOperation {
    /// The effect-local operation spelling.
    pub name: SurfaceName,
    /// The declared source value type.
    pub annotation: SurfaceType,
    /// The complete operation signature span.
    pub span: Span,
}

/// One source implementation declaration with flat method equations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceImplementation {
    /// Whether the anonymous implementation fact is exported.
    pub public: bool,
    /// The optional complete explicit type-parameter list.
    pub type_parameters: Option<Vec<SurfaceTypeParameter>>,
    /// The complete implemented interface application.
    pub head: SurfaceInterfaceApplication,
    /// Ordered implementation prerequisites.
    pub prerequisites: Vec<SurfaceRequirement>,
    /// Flat method equations in source order.
    pub equations: Vec<SurfaceEquation>,
    /// The complete implementation declaration span.
    pub span: Span,
}

/// A source global definition and its presentation-specific payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceDefinition {
    /// Whether the global is exported from its defining module.
    pub public: bool,
    /// The definition presentation.
    pub kind: SurfaceDefinitionKind,
    /// The complete definition span.
    pub span: Span,
}

/// The closed Ash global-definition family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceDefinitionKind {
    /// An external interface followed by an equation.
    Equational(EquationalGlobal),
    /// An inline operational function definition.
    InlineOperational(InlineOperationalGlobal),
}

/// The source structure retained for an equational global.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EquationalGlobal {
    /// The separately written external interface.
    pub interface: SurfaceExternalInterface,
    /// The nonempty contiguous clause group.
    pub equations: Vec<SurfaceEquation>,
}

/// One external name and type interface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceExternalInterface {
    /// The declared global name.
    pub name: SurfaceName,
    /// The optional complete explicit type-parameter list.
    pub type_parameters: Option<Vec<SurfaceTypeParameter>>,
    /// The declared type.
    pub annotation: SurfaceType,
    /// Ordered explicit interface requirements.
    pub requirements: Vec<SurfaceRequirement>,
    /// The complete interface span.
    pub span: Span,
}

/// One equation head and body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceEquation {
    /// The name repeated by the equation head.
    pub name: SurfaceName,
    /// Patterns consuming successive arrow domains.
    pub patterns: Vec<SurfacePattern>,
    /// The equation body.
    pub body: SurfaceExpr,
    /// The complete equation span.
    pub span: Span,
}

/// The source structure retained for an inline operational global.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InlineOperationalGlobal {
    /// The complete source header before the body.
    pub header: SurfaceInlineOperationalHeader,
    /// The operational body.
    pub body: SurfaceBlock,
}

/// The header of an inline operational global.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceInlineOperationalHeader {
    /// The global function name.
    pub name: SurfaceName,
    /// The optional complete explicit type-parameter list.
    pub type_parameters: Option<Vec<SurfaceTypeParameter>>,
    /// The nonempty operational parameter vector.
    pub parameters: Vec<SurfaceTypedPattern>,
    /// The declared result type.
    pub result_type: SurfaceType,
    /// The optional explicit effect row on the result computation.
    pub result_effects: Option<SurfaceEffectRow>,
    /// The optional written authority transition on the result computation.
    pub result_authority: Option<SurfaceAuthorityContract>,
    /// Ordered explicit interface requirements.
    pub requirements: Vec<SurfaceRequirement>,
    /// The complete header span, excluding the body.
    pub span: Span,
}

/// One complete source interface application outside the ordinary type algebra.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceInterfaceApplication {
    /// The unqualified or module-qualified interface reference.
    pub interface: SurfaceReference,
    /// The nonempty ordered type arguments.
    pub arguments: Box<[SurfaceType]>,
    /// The complete interface application span.
    pub span: Span,
}

/// One explicit interface requirement outside the ordinary type algebra.
pub type SurfaceRequirement = SurfaceInterfaceApplication;

/// A source expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceExpr {
    /// The expression payload.
    pub kind: SurfaceExprKind,
    /// The complete expression span.
    pub span: Span,
    pub(crate) diagnostic: Option<Box<crate::syntax::DiagnosticLocation>>,
}

/// The closed Ash expression family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceExprKind {
    /// An expression capture referenced from a syntax template.
    TemplateSplice(SurfaceName),
    /// An imported expression syntax invocation awaiting expansion.
    SyntaxInvocation {
        /// The selected local spelling.
        name: SurfaceName,
        /// The ordered identifier and protected expression captures.
        captures: Vec<SurfaceSyntaxCapture>,
    },
    /// An arbitrary-precision integer literal.
    Integer(Integer),
    /// An experimental decoded UTF-8 string literal.
    String(String),
    /// A Boolean literal.
    Boolean(bool),
    /// The unit value.
    Unit,
    /// An unresolved unqualified or module-qualified source name.
    Name(SurfaceReference),
    /// A strict structural tuple.
    Tuple(Vec<SurfaceExpr>),
    /// Strict unary application.
    Apply(ApplicationExpr),
    /// Integer multiplication.
    Multiply(BinaryExpr),
    /// Integer addition.
    Add(BinaryExpr),
    /// Integer equality.
    Equal(BinaryExpr),
    /// A sequential block.
    Block(SurfaceBlock),
    /// An anonymous unary function.
    Function(FunctionExpr),
    /// A constructorless fresh lexical Scope binder and its body.
    Scope(Box<SurfaceScopeExpr>),
    /// A structured total match.
    Match(SurfaceMatchExpr),
    /// An operation request with a primary operand.
    Perform(SurfacePerformExpr),
    /// A lexical handler for one exact effect instance.
    Handle(SurfaceHandleExpr),
    /// A resume request owned by the nearest operation clause.
    Resume(Box<SurfaceExpr>),
    /// A parsed acquisition, pending resource identity and lifetime checking.
    Resource(Box<SurfaceResourceExpr>),
    /// A lexical region whose identity is available during provider preparation.
    Region(Box<SurfaceRegionExpr>),
    /// Selection of an existing region for fresh construction only.
    RegionSelection(Box<SurfaceRegionSelectionExpr>),

    /// A lexical fresh-window scope rooted in authenticated native state.

    /// An instance of an experimental source resource assembly.
    ProviderResource(Box<SurfaceProviderResourceExpr>),
    /// An empty-chain scope, pending hook API and effect checking.
    Hook(Box<SurfaceHookExpr>),
    /// A scoped transformer, pending hook API and lifetime checking.
    Registration(Box<SurfaceRegistrationExpr>),
    /// A scoped action, pending cleanup type and lifetime checking.
    Cleanup(Box<SurfaceCleanupExpr>),
    /// Nullary consumption of the nearest clause's captured continuation.
    Discard,
    /// Nullary transfer of the nearest private checkpoint clause's capture.
    Retain,
}

/// One invocation's captured syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceSyntaxCapture {
    /// A protected, unexpanded expression.
    Expression(SurfaceExpressionCapture),
    /// An identifier with its caller spelling, context and origin.
    Identifier(SurfaceIdentifierCapture),
    /// A protected, unresolved type.
    Type(SurfaceTypeCapture),
    /// A protected, unresolved pattern.
    Pattern(SurfacePatternCapture),
    /// A complete declaration's retained source syntax.
    Declaration(SurfaceDeclarationCapture),
    /// Ordered captures retained at one repetition level.
    Repeated(Arc<SurfaceRepeatedCapture>),
}

/// Values retained at one level of a repeated capture.
#[derive(Debug, Eq, PartialEq)]
pub struct SurfaceRepeatedCapture {
    pub(crate) values: Vec<SurfaceSyntaxCapture>,
}

/// An identifier and its retained syntax origin.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceIdentifierCapture {
    pub(crate) name: SurfaceName,
    pub(crate) origin: crate::syntax::MacroOrigin,
}

/// Quote-site identities owned by one protected expression.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) enum CapturedQuoteSites {
    #[default]
    Empty,
    /// Unissued sites belonging to this capture's own immutable expression.
    Owned(Vec<crate::syntax::SurfaceQuoteSite>),
    /// A generic deep copy cannot carry its original callee identities.
    Lost,
}

/// An expression and its immutable, protected syntax contents.
#[derive(Debug, Eq, PartialEq)]
pub struct SurfaceExpressionCapture {
    pub(crate) expression: SurfaceExpr,
    pub(crate) contents: Arc<[crate::syntax::MacroOutputNode]>,
    pub(crate) contains_protected_type: bool,
    pub(crate) quote_sites: CapturedQuoteSites,
}

impl Clone for SurfaceExpressionCapture {
    fn clone(&self) -> Self {
        let quote_sites = match &self.quote_sites {
            CapturedQuoteSites::Empty => CapturedQuoteSites::Empty,
            CapturedQuoteSites::Owned(_) | CapturedQuoteSites::Lost => CapturedQuoteSites::Lost,
        };
        Self {
            expression: self.expression.clone(),
            contents: Arc::clone(&self.contents),
            contains_protected_type: self.contains_protected_type,
            quote_sites,
        }
    }
}

/// A type and its immutable, protected syntax contents.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceTypeCapture {
    pub(crate) ty: SurfaceType,
    pub(crate) contents: Arc<[crate::syntax::MacroOutputNode]>,
}

/// A pattern and its immutable, protected syntax contents.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfacePatternCapture {
    pub(crate) pattern: SurfacePattern,
    pub(crate) contents: Arc<[crate::syntax::MacroOutputNode]>,
}

/// One complete declaration's immutable syntax contents.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceDeclarationCapture {
    pub(crate) contents: Arc<[crate::syntax::MacroOutputNode]>,
}

/// The closed set of builtin acquisition designators.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceResourceKind {
    /// A scoped mutable integer cell.
    Cell,
}

/// Source ownership of one builtin acquisition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceResourceExpr {
    /// The contextual designator selected after `resource`.
    pub kind: SurfaceResourceKind,
    /// The uppercase rigid identity binder, scoped only over `body`.
    pub identity: SurfaceName,
    /// The ordinary handle binder, scoped only over `body`.
    pub handle: SurfaceName,
    /// The primary initializer evaluated in the preceding scope.
    pub initializer: SurfaceExpr,
    /// The block owned by this acquisition.
    pub body: SurfaceBlock,
}

/// Source ownership of one lexical region declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceRegionExpr {
    /// The uppercase prospective region identity, scoped over provider and body.
    pub identity: SurfaceName,
    /// The live access binder, scoped only over the body.
    pub handle: SurfaceName,
    /// The optional explicit allocator pair, evaluated under the preceding selection.
    pub provider: Option<SurfaceExpr>,
    /// The block owned by this region.
    pub body: SurfaceBlock,
}

/// Source ownership of one allocation selection and its restoration boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceRegionSelectionExpr {
    /// The primary operand naming existing live region access.
    pub region: SurfaceExpr,
    /// The block evaluated with the selected allocation default.
    pub body: SurfaceBlock,
}

/// Source ownership of one generative lexical Scope binder.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceScopeExpr {
    /// The uppercase Scope identity, bound only over this body.
    pub identity: SurfaceName,
    /// The body checked and executed under one fresh activation.
    pub body: SurfaceBlock,
}

/// Source ownership of one empty-chain hook scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceHookExpr {
    /// The exact written target; this form introduces no source binder.
    pub effect: SurfaceEffectInstance,
    /// The block owned by this scope.
    pub body: SurfaceBlock,
}

/// Source ownership of one scoped hook registration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceRegistrationExpr {
    /// The exact written target; this form introduces no source binder.
    pub effect: SurfaceEffectInstance,
    /// The primary transformer evaluated in the preceding context.
    pub transformer: SurfaceExpr,
    /// The block executed with the registration active.
    pub body: SurfaceBlock,
}

/// Source ownership of one cleanup invocation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceCleanupExpr {
    /// The action evaluated in the preceding context.
    pub action: SurfaceExpr,
    /// The block executed with the cleanup obligation active.
    pub body: SurfaceBlock,
}

/// One explicit source operation request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfacePerformExpr {
    pub effect: SurfaceReference,
    pub arguments: Vec<SurfaceType>,
    pub operation: SurfaceName,
    pub operand: Box<SurfaceExpr>,
}

/// One finite direct-provider window. The fresh argument position comes from
/// the exact declared family; this syntax alone grants no native permission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceProviderResourceExpr {
    pub family: SurfaceReference,
    pub arguments: Vec<SurfaceType>,
    pub handle: SurfaceName,
    pub initializer: SurfaceExpr,
    pub body: SurfaceBlock,
}

/// One lexical source handler.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceHandleExpr {
    pub body: Box<SurfaceExpr>,
    pub effect: SurfaceEffectInstance,
    /// Optional actual store used to establish a private retained-control root.
    pub store: Option<Box<SurfaceExpr>>,
    pub clauses: Vec<SurfaceHandlerClause>,
}

/// One source-ordered handler operation clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceHandlerClause {
    pub operation: SurfaceName,
    pub pattern: SurfacePattern,
    pub body: SurfaceExpr,
    pub span: Span,
}

/// A structured match expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceMatchExpr {
    /// The scrutinee evaluated once.
    pub scrutinee: Box<SurfaceExpr>,
    /// Source-ordered arms.
    pub arms: Vec<SurfaceMatchArm>,
}

/// One source match arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceMatchArm {
    /// The arm pattern.
    pub pattern: SurfacePattern,
    /// The selected body.
    pub body: SurfaceExpr,
    /// The complete arm span.
    pub span: Span,
}

/// A binary source expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BinaryExpr {
    /// The left operand.
    pub left: Box<SurfaceExpr>,
    /// The right operand.
    pub right: Box<SurfaceExpr>,
    /// The exact source span of the binary operator token.
    pub operator_span: Span,
}

/// A unary application expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ApplicationExpr {
    /// The function position.
    pub function: Box<SurfaceExpr>,
    /// The argument position.
    pub argument: Box<SurfaceExpr>,
}

/// A sequential block expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceBlock {
    /// Ordered local declarations.
    pub declarations: Vec<SurfaceLocalDeclaration>,
    /// The block's required result expression.
    pub result: Box<SurfaceExpr>,
    /// The complete braced span.
    pub span: Span,
}

/// The closed Ash local-declaration family.
#[derive(Clone, Debug, Eq, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum SurfaceLocalDeclaration {
    /// Exact methods supplied to the following lexical remainder.
    Evidence(Box<SurfaceLexicalEvidence>),
    /// A sequential nonrecursive binding.
    Binding(Box<SurfaceBinding>),
    /// A simultaneous recursive binding group.
    Recursive(SurfaceRecursiveGroup),
    /// A private nominal representation declaration.
    Newtype(SurfaceTypeDeclaration),
}

/// One sequential exact interface evidence declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceLexicalEvidence {
    /// Complete interface application.
    pub application: SurfaceInterfaceApplication,
    /// Supplied equations in source order.
    pub equations: Vec<SurfaceEquation>,
    /// Complete declaration span.
    pub span: Span,
}

/// One simultaneous local recursive binding group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceRecursiveGroup {
    /// Members in source order.
    pub members: Vec<SurfaceRecursiveMember>,
    /// The complete group from `let` through its final initializer.
    pub span: Span,
}

/// One source member of a recursive binding group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceRecursiveMember {
    /// The `let rec` or `and` delimiter introducing this member.
    pub introducer_span: Span,
    /// The introduced binder.
    pub binder: SurfaceBinder,
    /// Whether the binder is an identifier-capture splice.
    pub(crate) binder_splice: bool,
    /// The required declared monotype.
    pub annotation: SurfaceType,
    /// The initializer expression.
    pub initializer: SurfaceExpr,
    /// The member from its binder through its initializer.
    pub span: Span,
}

/// One immutable local binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceBinding {
    /// The irrefutable source pattern.
    pub pattern: SurfacePattern,
    /// Its optional type annotation.
    pub annotation: Option<SurfaceType>,
    /// The initializer expression.
    pub initializer: SurfaceExpr,

    /// The complete binding span.
    pub span: Span,
}

/// An anonymous function expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionExpr {
    /// The unary domain pattern; comma syntax forms one tuple pattern.
    pub parameter: SurfacePattern,
    /// The braced body.
    pub body: SurfaceBlock,
}

/// An unresolved source name and its exact span.
#[derive(Clone, Debug, Eq)]
pub struct SurfaceName {
    /// The source spelling.
    pub text: String,
    /// The exact name span.
    pub span: Span,
    /// The compiler-issued template introduction, or zero for written names.
    pub(crate) introduction: usize,
    /// The invocation that introduced this template name, if any.
    pub(crate) introduced_at: Option<Span>,
    /// Whether this identifier was written in source, including when captured.
    pub(crate) written: bool,
    /// Diagnostic origin of this emitted name occurrence, if present.
    pub(crate) diagnostic: Option<Box<crate::syntax::DiagnosticLocation>>,
}

impl PartialEq for SurfaceName {
    fn eq(&self, other: &Self) -> bool {
        // Diagnostic origin does not change name or placeholder identity.
        self.text == other.text
            && self.span == other.span
            && self.introduction == other.introduction
            && self.introduced_at == other.introduced_at
            && self.written == other.written
    }
}

/// One declaration-level source type parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceTypeParameter {
    /// The source spelling and exact name span.
    pub name: SurfaceName,
    /// The optional explicit kind annotation.
    pub kind: Option<SurfaceKind>,
    /// The complete parameter span, including its annotation when present.
    pub span: Span,
}

/// One source kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceKind {
    /// The kind payload.
    pub kind: SurfaceKindKind,
    /// The complete kind span, including grouping delimiters when present.
    pub span: Span,
}

/// The closed source kind family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceKindKind {
    /// The kind of ordinary value types.
    Type,
    /// The kind of computation effect rows.
    EffectRow,
    /// The kind of generative lexical scope identities.
    Scope,
    /// A right-associated kind function.
    Function {
        /// The argument kind.
        domain: Box<SurfaceKind>,
        /// The result kind.
        codomain: Box<SurfaceKind>,
    },
}

/// An unresolved source reference, with qualification retained structurally.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceReference {
    /// A name resolved in the current lexical and imported namespaces.
    Unqualified(SurfaceName),
    /// A member selected through one imported module alias.
    Qualified(SurfaceQualifiedName),
}

impl SurfaceReference {
    /// Returns the referenced member spelling.
    #[must_use]
    pub const fn member(&self) -> &SurfaceName {
        match self {
            Self::Unqualified(name) => name,
            Self::Qualified(name) => &name.member,
        }
    }

    /// Returns the module alias for a qualified reference.
    #[must_use]
    pub const fn qualifier(&self) -> Option<&SurfaceName> {
        match self {
            Self::Unqualified(_) => None,
            Self::Qualified(name) => Some(&name.qualifier),
        }
    }

    /// Returns the complete reference span.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Unqualified(name) => name.span,
            Self::Qualified(name) => name.span,
        }
    }

    pub(crate) fn diagnostic_location(&self) -> Option<Box<crate::syntax::DiagnosticLocation>> {
        let mut location = self.qualifier().and_then(|name| name.diagnostic.clone());
        if let Some(member) = &self.member().diagnostic {
            if let Some(location) = &mut location {
                location.add_cause(member);
            } else {
                location = Some(member.clone());
            }
        }
        location
    }
}

/// One module-qualified source reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceQualifiedName {
    /// The imported module alias before the dot.
    pub qualifier: SurfaceName,
    /// The selected member after the dot.
    pub member: SurfaceName,
    /// The complete qualifier, dot, and member span.
    pub span: Span,
}

/// A binder retained separately from later binder identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceBinder {
    /// The source spelling and span.
    pub name: SurfaceName,
    /// The complete binder span.
    pub span: Span,
}

/// One binder with a source type annotation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceTypedBinder {
    /// The introduced binder.
    pub binder: SurfaceBinder,
    /// Its required type.
    pub annotation: SurfaceType,
    /// The complete typed-binder span.
    pub span: Span,
}

/// One pattern with a source type annotation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceTypedPattern {
    /// The source pattern.
    pub pattern: SurfacePattern,
    /// Its required type.
    pub annotation: SurfaceType,
    /// The complete typed-pattern span.
    pub span: Span,
}

/// One source pattern and its complete span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfacePattern {
    /// The pattern payload.
    pub kind: SurfacePatternKind,
    /// The complete pattern span.
    pub span: Span,
    pub(crate) diagnostic: Option<Box<crate::syntax::DiagnosticLocation>>,
}

/// The closed source pattern family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfacePatternKind {
    /// An identifier capture used as a template pattern.
    TemplateSplice(SurfaceName),
    /// An ordinary binding pattern.
    Binder(SurfaceBinder),
    /// A nonbinding wildcard.
    Wildcard,
    /// A Boolean literal pattern.
    Boolean(bool),
    /// The unit pattern.
    Unit,
    /// A structural tuple pattern.
    Tuple(Vec<SurfacePattern>),
    /// A nominal constructor pattern with an optional semantic payload.
    Constructor {
        /// The unresolved unqualified or module-qualified constructor reference.
        name: SurfaceReference,
        /// Its optional payload pattern.
        payload: Option<Box<SurfacePattern>>,
    },
}

/// A source type.
#[derive(Clone, Debug, Eq)]
pub struct SurfaceType {
    /// The type payload.
    pub kind: SurfaceTypeKind,
    /// The complete accepted type span.
    pub span: Span,
    pub(crate) diagnostic: Option<Box<crate::syntax::DiagnosticLocation>>,
}

impl PartialEq for SurfaceType {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.span == other.span
    }
}

/// The closed Ash type family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceTypeKind {
    /// Written permission and/or lexical support bounds on an atomic or grouped value type.
    Qualified {
        /// The type shape with its independently checked inner contract.
        ty: Box<SurfaceType>,
        /// Omitted on support-only annotations, preserving the underlying permissions.
        usage: Option<crate::types::ValueUsage>,
        /// The explicitly written retained support bound, including an empty bound.
        support: Option<SurfaceScopeSupport>,
    },
    /// A tagged complete row argument, admitted only in an owner application.
    RowArgument(SurfaceEffectRow),
    /// Arbitrary-precision integers.
    Int,
    /// Experimental immutable byte sequences.
    Bytes,
    /// Experimental immutable UTF-8 strings.
    String,
    /// Boolean values.
    Bool,
    /// The unit value.
    Unit,
    /// An unresolved unqualified or module-qualified nominal type reference.
    Named(SurfaceReference),
    /// A named type constructor applied to one or more arguments.
    Application {
        /// The unqualified or module-qualified type-constructor reference.
        constructor: SurfaceReference,
        /// Nonempty arguments in source order.
        arguments: Vec<SurfaceType>,
    },
    /// A structural tuple with at least two elements.
    Tuple(Vec<SurfaceType>),
    /// A unary function type.
    Function(FunctionType),
}

/// A unary function type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionType {
    /// The parameter type.
    pub domain: Box<SurfaceType>,
    /// The result type.
    pub codomain: Box<SurfaceType>,
    /// The explicitly written latent row on this codomain, when present.
    pub effects: Option<SurfaceEffectRow>,
    /// The optional explicitly written phase pre/post contract on this computation.
    pub authority: Option<SurfaceAuthorityContract>,
}

/// One written finite retained-support bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceScopeSupport {
    /// Scope references and Type projections in written order.
    pub atoms: Vec<SurfaceSupportAtom>,
    /// The complete `@ { ... }` span.
    pub span: Span,
}

/// One finite support atom, before its exact binder/nominal authentication.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SurfaceSupportAtom {
    Scope(SurfaceReference),
    TypeParameter { name: SurfaceName, span: Span },
}

/// One written callable phase contract; apartness is inferred during formation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceAuthorityContract {
    /// Written phase steps in source order.
    pub steps: Vec<SurfaceAuthorityStep>,
    /// The complete `state { ... }` span.
    pub span: Span,
}

/// One phase precondition and postcondition for a scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceAuthorityStep {
    /// The unresolved lexical scope reference.
    pub scope: SurfaceReference,
    /// The validated incoming phase.
    pub before: crate::types::ScopePhase,
    /// The validated outgoing phase.
    pub after: crate::types::ScopePhase,
    /// The exact incoming phase token span.
    pub before_span: Span,
    /// The exact outgoing phase token span.
    pub after_span: Span,
    /// The complete step span.
    pub span: Span,
}

/// One written effect row on a computation codomain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceEffectRow {
    /// Known effect instances in source order.
    pub effects: Vec<SurfaceEffectInstance>,
    /// The optional open tail parameter.
    pub tail: Option<SurfaceName>,
    /// The complete braced row span.
    pub span: Span,
}

/// One unresolved effect instance and its ordinary type arguments.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceEffectInstance {
    /// The unqualified or module-qualified effect reference.
    pub effect: SurfaceReference,
    /// Ordered written arguments.
    pub arguments: Vec<SurfaceType>,
    /// The complete instance span.
    pub span: Span,
}

/// An experimental source resource assembly; checking supplies lifecycle authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceResourceDefinition {
    /// Module export visibility.
    pub public: bool,
    /// Opaque access-family name.
    pub name: SurfaceName,
    /// Ordered parameters; the first denotes fresh instance identity.
    pub parameters: Vec<SurfaceTypeParameter>,
    /// Initializer type template.
    pub input: SurfaceType,
    /// Controlled provider state type template.
    pub state: SurfaceType,
    /// Report result type template.
    pub result: SurfaceType,
    /// Sole answer parameter scoped over the result template.
    pub answer: SurfaceTypeParameter,
    /// Sealed forwarding interface application.
    pub provider: SurfaceRequirement,
    /// Effect implemented by the handler templates.
    pub provided: SurfaceEffectInstance,
    /// Registered effect interpreted only inside provider templates.
    pub interpreted: SurfaceEffectInstance,
    /// Optional A-0 family template; resolution and checking supply authority.
    pub family: Option<SurfaceResourceFamily>,
    /// Acquire input binder.
    pub acquire_binder: SurfaceName,
    /// Acquisition expression template.
    pub acquire: SurfaceExpr,
    /// Finish state binder.
    pub finish_binder: SurfaceName,
    /// Completion expression template.
    pub finish: SurfaceExpr,
    /// State binder shared by handler clauses.
    pub handlers_binder: SurfaceName,
    /// Source handler clause templates.
    pub handlers: Vec<SurfaceHandlerClause>,
    /// Complete declaration span.
    pub span: Span,
}

/// One experimental resource family template, without checked evidence authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SurfaceResourceFamily {
    /// Payload parameter scoped over this template, separate from the answer.
    pub parameter: SurfaceTypeParameter,
    /// Written requirements; checking authenticates the sealed layout relation.
    pub requirements: Vec<SurfaceRequirement>,
    /// Forwarding interface application template.
    pub provider: SurfaceRequirement,
    /// Effect implemented by the family handler clauses.
    pub provided: SurfaceEffectInstance,
    /// Registered effect interpreted inside those clauses.
    pub interpreted: SurfaceEffectInstance,
    /// Provider state binder shared by this family's clauses.
    pub handlers_binder: SurfaceName,
    /// Source handler templates, retaining their original spans.
    pub handlers: Vec<SurfaceHandlerClause>,
    /// Complete family block span.
    pub span: Span,
}
