//! Exact constructor-scheme authentication; Source tests cover full admission.

use super::*;
use crate::{
    interface::InterfaceConstraintBudget,
    module::ModuleId,
    types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectInstance, ScopePhase, SupportAtom,
    },
};

struct Fixture {
    registry: ResolvedRegistry,
    owner: NominalTypeId,
    parameters: Vec<ResolvedTypeVariable>,
    payload: Type,
}

impl Fixture {
    fn new() -> Self {
        let source = crate::source::SourceFile::new("constructor-scheme.ash", "Scoped").unwrap();
        let origin = Origin::Source(
            source
                .span(crate::source::ByteRange::new(0, 6).unwrap())
                .unwrap(),
        );
        let owner = NominalTypeId::new(ModuleId::new(72), 0);
        let parameters: Vec<_> = ["S", "T"]
            .into_iter()
            .enumerate()
            .map(|(index, spelling)| ResolvedTypeVariable {
                id: TypeVariableId::resolved(ModuleId::new(72), index as u32),
                spelling: spelling.to_owned(),
                kind: Kind::Scope,
                origin: origin.clone(),
            })
            .collect();
        let support = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Variable(parameters[0].id))],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let payload = Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            support.clone(),
        );
        // These are query facts, not a claim of independently checked source
        // provenance. The consumer below authenticates the exact scheme mirror.
        let constructor = ConstructorId::new(owner, 0);
        let registry = ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Unrestricted,
                support: Some(support),
                spelling: "Scoped".to_owned(),
                constructors: Box::new([constructor]),
                representation: None,
                representation_provenance: None,
                origin: origin.clone(),
            }],
            vec![ResolvedConstructor {
                id: constructor,
                owner,
                spelling: "Scoped".to_owned(),
                payload: Some(payload.clone()),
                origin,
            }],
        )
        .with_type_parameters(vec![(owner, parameters.clone())]);
        Self {
            registry,
            owner,
            parameters,
            payload,
        }
    }

    fn scope(&self, index: usize) -> ScopeAtom {
        ScopeAtom::Variable(self.parameters[index].id)
    }

    fn scheme(&self) -> ConstrainedScheme {
        canonical_constructor_scheme(
            self.owner,
            &self.parameters,
            Some(&self.payload),
            &self.registry,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }

    fn authenticate(
        &self,
        scheme: &ConstrainedScheme,
        work: &mut TypeWorkBudget,
        constraints: &mut InterfaceConstraintBudget,
    ) -> Result<(), ResolvedBuildFailure> {
        authenticate_constructor_scheme_parts(
            ConstructorId::new(self.owner, 0),
            Some(&self.payload),
            scheme,
            &self.parameters,
            &self.registry,
            work,
            constraints,
        )
    }

    fn rejects(&self, scheme: &ConstrainedScheme) {
        assert_eq!(
            self.authenticate(
                scheme,
                &mut TypeWorkBudget::unbounded(),
                &mut InterfaceConstraintBudget::with_limit(usize::MAX),
            ),
            Err(ResolvedBuildFailure::InvalidState),
        );
    }
}

fn computation(scheme: &mut ConstrainedScheme) -> &mut ComputationType {
    let Type::EffectfulFunction(_, computation) = &mut scheme.value_type else {
        panic!("a supported constructor needs a computation contract even with an empty row");
    };
    computation
}

#[test]
fn exact_generated_contract_preserves_only_retained_scope_liveness() {
    let fixture = Fixture::new();
    let scheme = fixture.scheme();
    let view = scheme.value_type().function_view().unwrap();
    assert_eq!(
        view.authority().unwrap().steps(),
        &[AuthorityStep::new(
            fixture.scope(0),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
    );
    fixture
        .authenticate(
            &scheme,
            &mut TypeWorkBudget::unbounded(),
            &mut InterfaceConstraintBudget::with_limit(usize::MAX),
        )
        .unwrap();
}

#[test]
fn dropping_live_premises_cannot_recover_an_identity_constructor_scheme() {
    let fixture = Fixture::new();
    let mut scheme = fixture.scheme();
    computation(&mut scheme).authority = AuthorityContract::identity();
    fixture.rejects(&scheme);
    let Type::EffectfulFunction(domain, result) =
        std::mem::replace(&mut scheme.value_type, Type::Unit)
    else {
        unreachable!()
    };
    scheme.value_type = Type::Function(domain, Box::new(result.value));
    fixture.rejects(&scheme);
}

#[test]
fn generated_constructors_cannot_claim_a_phase_change() {
    let fixture = Fixture::new();
    let mut scheme = fixture.scheme();
    computation(&mut scheme).authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            fixture.scope(0),
            ScopePhase::Live,
            ScopePhase::Closed,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    fixture.rejects(&scheme);
}

#[test]
fn an_unretained_scope_name_cannot_add_a_constructor_precondition() {
    let fixture = Fixture::new();
    let mut scheme = fixture.scheme();
    computation(&mut scheme).authority = AuthorityContract::new_with_budget(
        [0, 1].map(|index| {
            AuthorityStep::new(fixture.scope(index), ScopePhase::Live, ScopePhase::Live)
        }),
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    fixture.rejects(&scheme);
}

#[test]
fn extra_apartness_is_not_the_canonical_constructor_contract() {
    let fixture = Fixture::new();
    let mut scheme = fixture.scheme();
    computation(&mut scheme).authority = AuthorityContract::with_apartness_with_budget(
        [AuthorityStep::new(
            fixture.scope(0),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        [(fixture.scope(0), fixture.scope(1))],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    fixture.rejects(&scheme);
}

#[test]
fn accepting_computation_contracts_does_not_accept_an_arbitrary_operation_row() {
    let fixture = Fixture::new();
    let mut scheme = fixture.scheme();
    computation(&mut scheme).effects = EffectRow::singleton(EffectInstance::new(
        EffectId::new(ModuleId::new(72), 0),
        Box::new([]),
    ));
    fixture.rejects(&scheme);
}

#[test]
fn scheme_authentication_uses_both_existing_cumulative_ledgers() {
    let fixture = Fixture::new();
    let scheme = fixture.scheme();
    let mut work = TypeWorkBudget::unbounded();
    let mut constraints = InterfaceConstraintBudget::with_limit(usize::MAX);
    work.charge(7).unwrap();
    constraints.charge(11).unwrap();
    fixture
        .authenticate(&scheme, &mut work, &mut constraints)
        .unwrap();
    assert!(work.used() > 7);
    assert!(constraints.used() > 11);
    for limit in 7..work.used() {
        let mut short = TypeWorkBudget::with_limit(limit);
        short.charge(7).unwrap();
        assert_eq!(
            fixture.authenticate(
                &scheme,
                &mut short,
                &mut InterfaceConstraintBudget::with_limit(usize::MAX)
            ),
            Err(ResolvedBuildFailure::TypeResource),
        );
        assert!(short.used() <= limit);
    }
    for limit in 11..constraints.used() {
        let mut short = InterfaceConstraintBudget::with_limit(limit);
        short.charge(11).unwrap();
        assert_eq!(
            fixture.authenticate(&scheme, &mut TypeWorkBudget::unbounded(), &mut short),
            Err(ResolvedBuildFailure::ConstraintResource),
        );
        assert!(short.used() <= limit);
    }
    let mut exact = TypeWorkBudget::with_limit(work.used());
    let mut exact_constraints = InterfaceConstraintBudget::with_limit(constraints.used());
    exact.charge(7).unwrap();
    exact_constraints.charge(11).unwrap();
    fixture
        .authenticate(&scheme, &mut exact, &mut exact_constraints)
        .unwrap();
    assert_eq!(exact.used(), work.used());
    assert_eq!(exact_constraints.used(), constraints.used());
}
