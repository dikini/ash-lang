pub opaque type Token = HiddenToken
pub opaque type Identifier = HiddenIdentifier
pub opaque type ExpressionFragment = HiddenExpressionFragment(Int, QuoteHoles)
pub opaque type Input = HiddenInput
pub opaque type Origin = HiddenOrigin
pub opaque type ParseFailure = HiddenParseFailure

pub type Syntax = Syntax(Nodes)
pub type Nodes = NoNodes
    | MoreNodes(Node, Nodes)
pub type Node = TokenNode(Token, Origin)
    | IdentifierNode(Identifier, Origin)
    | GroupNode(Delimiter, Syntax, Origin)
    | ExpressionNode(ExpressionFragment, Origin)
    | TypeNode(TypeFragment, Origin)
    | PatternNode(PatternFragment, Origin)
    | DeclarationNode(DeclarationFragment, Origin)
pub type Delimiter = Parentheses
    | Braces
pub type Origins = NoOrigins
    | MoreOrigins(Origin, Origins)
pub type Capture = ExpressionCapture(ExpressionFragment)
    | IdentifierCapture(Identifier, Origin)
    | TypeCapture(TypeFragment)
    | PatternCapture(PatternFragment)
    | DeclarationCapture(DeclarationFragment)
    | RepeatedCapture(Captures)
pub type CaptureResult = Captured(Capture)
    | MissingCapture
pub type OriginsResult = Combined(Origin)
    | MissingOrigins
pub type IdentifierResult = MadeIdentifier(Identifier)
    | InvalidIdentifier
pub type TokenKind = Wildcard
    | IntegerLiteral
    | StringLiteral
    | True
    | False
    | Fn
    | Let
    | Rec
    | And
    | Type
    | Newtype
    | Match
    | With
    | Using
    | Import
    | As
    | Pub
    | Opaque
    | Interface
    | Impl
    | Where
    | IntType
    | BytesType
    | StringType
    | BoolType
    | UnitType
    | At
    | Dot
    | Colon
    | Equal
    | EqualEqual
    | Plus
    | Star
    | Arrow
    | FatArrow
    | Pipe
    | Bang
    | Comma
    | Less
    | Greater
    | LineEnd
    | SyntaxKeyword
    | Dollar
    | LeftBracket
    | RightBracket
    | PlusPlus
    | TripleBang
    | PipeForward
    | FloatLiteral
    | Slash
pub type TokenResult = MadeToken(Token)
    | InvalidToken
pub type ParseResult = Parsed(ExpressionFragment)
    | ParseRejected(ParseFailure)
    | ParsedType(TypeFragment)
    | ParsedPattern(PatternFragment)
    | ParsedDeclaration(DeclarationFragment)
pub type MacroDiagnostic = MacroDiagnostic(String, Origin, Origins)
    | SyntaxDiagnostic(ParseFailure)
pub type MacroResult = Expanded(Syntax)
    | Rejected(MacroDiagnostic)

pub opaque type TypeFragment = HiddenTypeFragment
pub opaque type PatternFragment = HiddenPatternFragment
pub opaque type DeclarationFragment = HiddenDeclarationFragment
pub type Captures = NoCaptures
    | MoreCaptures(Capture, Captures)
type QuoteHoles = NoQuoteHoles
    | MoreQuoteHoles(ExpressionFragment, QuoteHoles)
