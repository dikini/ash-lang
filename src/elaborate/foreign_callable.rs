//! Ordinary callable wrappers derived from authenticated foreign operations.
use super::*;
use crate::resolved::ResolvedForeignCallable;

impl<F: CoreLoweringFamily> CoreElaborator<F> {
    pub(super) fn foreign_callable_provenanced_type(
        &mut self,
        callable: &ResolvedForeignCallable,
    ) -> Result<ProvenancedType, TypeError> {
        let ty = IterativeTypeOwner::new(
            self.registry
                .foreign_callable_value_type_with_budget(callable, &mut self.type_work)
                .map_err(|failure| match failure {
                    crate::resolved::ResolvedQualificationFailure::Resource => type_resource(),
                    _ => inference_failure(
                        TypeReason::ValueUsage,
                        callable.span,
                        "this foreign callable lacks an authenticated native signature",
                    ),
                })?,
        );
        let provenance = self.at_span_provenance(&ty, callable.span)?;
        Ok(ProvenancedType {
            ty: ty.into_inner(),
            provenance,
        })
    }

    pub(super) fn elaborate_foreign_callable(
        &mut self,
        callable: &ResolvedForeignCallable,
    ) -> Result<TypedNode, TypeError> {
        let header = ProvenancedTypeOwner::new(self.foreign_callable_provenanced_type(callable)?);
        let function = header.ty.function_view().ok_or_else(invalid_state)?;
        if !F::EFFECTS
            && (self.purpose != ElaborationPurpose::ModuleCheck
                || function.authority().is_some_and(|chi| !chi.is_identity()))
        {
            return Err(inference_failure(
                TypeReason::ValueUsage,
                callable.span,
                "checking this native authority contract requires its actual effect request",
            ));
        }
        self.elaborate_operation_callable(header, callable.operation, Origin::Source(callable.span))
    }

    pub(super) fn compiler_syntax_callable_provenanced_type(
        &mut self,
        callable: &crate::resolved::ResolvedCompilerSyntaxCallable,
    ) -> Result<ProvenancedType, TypeError> {
        let ty = IterativeTypeOwner::new(
            crate::compiler_syntax::callable_type(&self.registry, callable, &mut self.type_work)
                .map_err(|why| {
                    if why == crate::resolved::ResolvedBuildFailure::TypeResource {
                        type_resource()
                    } else {
                        invalid_state()
                    }
                })?,
        );
        let provenance = self.at_span_provenance(&ty, callable.span)?;
        Ok(ProvenancedType {
            ty: ty.into_inner(),
            provenance,
        })
    }

    pub(super) fn elaborate_compiler_syntax_callable(
        &mut self,
        callable: &crate::resolved::ResolvedCompilerSyntaxCallable,
    ) -> Result<TypedNode, TypeError> {
        let header =
            ProvenancedTypeOwner::new(self.compiler_syntax_callable_provenanced_type(callable)?);
        self.elaborate_operation_callable(header, callable.operation, callable.name.origin.clone())
    }

    fn elaborate_operation_callable(
        &mut self,
        header: ProvenancedTypeOwner,
        operation: crate::types::OperationId,
        origin: Origin,
    ) -> Result<TypedNode, TypeError> {
        let function = header.ty.function_view().ok_or_else(invalid_state)?;
        let row = function.effects().ok_or_else(invalid_state)?;
        let [instance] = row.known() else {
            return Err(invalid_state());
        };
        if row.tail().is_some() || instance.effect() != operation.owner() {
            return Err(invalid_state());
        }
        let instance = clone_effect_instance_with_budget(instance, &mut self.type_work)
            .map_err(|error| TypeError::Internal(error.into()))?;
        let domain = IterativeTypeOwner::new(self.pure_core_type(function.domain())?);
        let operand_type = IterativeTypeOwner::new(self.pure_core_type(function.domain())?);
        let result_type = IterativeTypeOwner::new(self.pure_core_type(function.value())?);
        let function_type = IterativeTypeOwner::new(self.pure_core_type(&header.ty)?);
        let row = self.core_effect_row(row)?;
        let parameter = self.builder.binder(domain.into_inner(), origin.clone())?;
        let operand =
            self.builder
                .variable(parameter.id(), operand_type.into_inner(), origin.clone())?;
        let body = self.push_effect_core(
            result_type.into_inner(),
            row,
            origin.clone(),
            EffectOperation::Request(RequestNode::new(instance, operation, operand)),
        )?;
        let node = self.construct_function(parameter, body, function_type.into_inner(), origin)?;
        let effects = self
            .builder
            .clone_node_effects_with_budget(node, &mut self.type_work)?;
        let header = header.into_inner();
        Ok(TypedNode {
            diagnostic: None,
            node,
            ty: header.ty,
            effects,
            provenance: header.provenance,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{PureExprKind, PureValue},
        module::{ModuleRoots, load_module_graph},
        resolve::{DependencyExports, resolve_module},
        types::{KindedArgument, ScopeAtom, ScopePhase},
    };
    use std::{
        fs,
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    fn fixture() -> ResolvedModule {
        struct Fixture(PathBuf);
        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let fixture = Fixture(std::env::temp_dir().join(format!(
            "ash-foreign-callable-lowering-{}-{id}",
            std::process::id(),
        )));
        fs::create_dir(&fixture.0).unwrap();
        let entry = fixture.0.join("entry.ash");
        fs::write(
            &entry,
            "pub foreign library Native {\n\
                 profile \"x86_64-unknown-linux-gnu\"\n\
                 symbol Transition<S: Scope, T: Scope> : Unit -> Unit state {S: Live -> Live, T: Live -> Closed} {\n\
                     name \"ash_transition\"\n\
                     callable transition\n\
                 }\n\
             }\n",
        )
        .unwrap();
        let graph = load_module_graph(&entry, &ModuleRoots::empty()).unwrap();
        let mut checked = Vec::<CheckedModule>::new();
        for loaded in graph.modules() {
            let dependencies = loaded
                .dependencies()
                .iter()
                .map(|edge| {
                    let dependency = checked
                        .iter()
                        .find(|checked| checked.module() == edge.target())
                        .expect("dependencies precede their importer");
                    DependencyExports::new(edge, dependency.exports()).unwrap()
                })
                .collect::<Vec<_>>();
            let resolved = resolve_module(loaded, &dependencies).unwrap();
            if loaded.id() == graph.entry() {
                return resolved;
            }
            checked.push(check_module(resolved).unwrap());
        }
        panic!("the loaded graph retains its entry module");
    }

    fn callable(module: &ResolvedModule) -> &ResolvedForeignCallable {
        module
            .definitions()
            .iter()
            .find_map(|definition| match &definition.kind {
                ResolvedDefinitionKind::ForeignCallable(callable) => Some(callable),
                _ => None,
            })
            .unwrap()
    }

    #[test]
    fn foreign_callable_header_maps_scope_row_and_authority_from_the_sealed_operation() {
        let module = fixture();
        let callable = callable(&module);
        let mut elaborator = EffectElaborator::for_module(&module).unwrap();
        let header = elaborator
            .foreign_callable_provenanced_type(callable)
            .unwrap();
        assert!(header.provenance.aligns(&header.ty));
        let function = header.ty.function_view().unwrap();
        assert_eq!(function.domain(), &Type::Unit);
        assert_eq!(function.value(), &Type::Unit);
        let instance = &function.effects().unwrap().known()[0];
        assert_eq!(instance.effect(), callable.operation.owner());
        for (actual, formal) in instance
            .arguments()
            .iter()
            .zip(callable.type_parameters.iter())
        {
            assert_eq!(actual, &KindedArgument::TypeArg(Type::Variable(formal.id)));
            assert!(!callable.operation_parameters.contains(&formal.id));
        }
        let contract = function.authority().unwrap();
        assert_eq!(contract.steps().len(), 2);
        assert_eq!(contract.apartness().len(), 1);
        let closing = contract
            .steps()
            .iter()
            .find(|step| step.after() == ScopePhase::Closed)
            .unwrap();
        assert_eq!(
            closing.scope(),
            ScopeAtom::Variable(callable.type_parameters[1].id),
        );
    }

    #[test]
    fn foreign_callable_body_is_an_ordinary_function_with_the_original_native_request() {
        let module = fixture();
        let callable = callable(&module);
        let mut elaborator = EffectElaborator::for_module(&module).unwrap();
        let lowered = elaborator.elaborate_foreign_callable(callable).unwrap();
        let actual_creation = elaborator
            .builder
            .clone_node_effects_with_budget(lowered.node, &mut elaborator.type_work)
            .unwrap();
        assert_eq!(lowered.effects, actual_creation);
        assert!(lowered.effects.is_empty());
        let (parameter, body) = {
            let node = elaborator
                .builder
                .checked_fragment_node(lowered.node, &mut elaborator.type_work)
                .unwrap();
            let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
                node.kind
            else {
                panic!("the wrapper is the actual common Function");
            };
            assert_eq!(node.ty, &lowered.ty);
            assert_eq!(node.origin, &Origin::Source(callable.span));
            assert_eq!(function.parameter().ty(), &Type::Unit);
            assert_eq!(function.parameter().origin(), node.origin);
            (function.parameter().id(), function.body())
        };
        let operand = {
            let node = elaborator
                .builder
                .checked_fragment_node(body, &mut elaborator.type_work)
                .unwrap();
            let EffectExprKind::Operation(EffectOperation::Request(request)) = node.kind else {
                panic!("the body must keep an actual native Request");
            };
            assert_eq!(node.ty, &Type::Unit);
            assert_eq!(node.origin, &Origin::Source(callable.span));
            assert_eq!(request.operation(), callable.operation);
            assert_eq!(
                request.effect(),
                &lowered
                    .ty
                    .function_view()
                    .unwrap()
                    .effects()
                    .unwrap()
                    .known()[0],
            );
            request.operand()
        };
        let node = elaborator
            .builder
            .checked_fragment_node(operand, &mut elaborator.type_work)
            .unwrap();
        let EffectExprKind::Pure(PureExprKind::Variable(variable)) = node.kind else {
            panic!("the exact wrapper parameter is passed once");
        };
        assert_eq!(node.ty, &Type::Unit);
        assert_eq!(node.origin, &Origin::Source(callable.span));
        assert_eq!(variable.binder(), parameter);
    }

    #[test]
    fn foreign_callable_changing_authority_cannot_hide_behind_a_pure_checking_stub() {
        let module = fixture();
        let mut elaborator = Elaborator::for_module(&module).unwrap();
        elaborator.purpose = ElaborationPurpose::ModuleCheck;
        let error = elaborator
            .elaborate_foreign_callable(callable(&module))
            .unwrap_err();
        assert!(matches!(
            error,
            TypeError::Source(diagnostic) if diagnostic.reason == TypeReason::ValueUsage
        ));
    }
}
