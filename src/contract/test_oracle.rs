//! Translate checked first-order terms to an ordinary executable test entry.

use std::{
    collections::{HashMap, HashSet},
    io,
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
};

use sha2::{Digest, Sha256};

use crate::{
    resolved::BinderId,
    source::{ByteRange, SourceFile},
    types::{ConstructorId, NominalTypeId, Type},
};

use super::{
    Formula, Relation,
    check::ContractSignature,
    logic::{CheckedFormula, DataSort, Pattern, Sort, Term},
    test_guard::TestGuard,
};

const OUTPUT_LIMIT: usize = 256 * 1024;
const AST_DEPTH_LIMIT: usize = 96;

mod method;
pub(super) use method::SelectedLawMethod;
pub(crate) use method::{GeneratedMethodCall, LawMethodRoute};

pub(super) const LAW_TEST_PROOF: &str = "ashSpecTestObservation";

/// Typed specialization that is available only to the executable test.
#[derive(Debug)]
pub(crate) struct LawObservation {
    pub(super) proposition: CheckedFormula,
    pub(super) values: Vec<(BinderId, Sort, Term)>,
    pub(super) operations: HashMap<BinderId, (Sort, Sort)>,
    pub(super) concrete_nested_operations: HashSet<BinderId>,
    pub(super) selected_methods: Vec<SelectedLawMethod>,
    pub(super) method_routes: Vec<Arc<LawMethodRoute>>,
}

impl LawObservation {
    pub(crate) fn uses_operation(&self, binder: BinderId) -> bool {
        self.operations.contains_key(&binder)
    }

    pub(crate) fn uses_method_subject(&self, source_name: &str) -> bool {
        self.method_routes.iter().any(|route| {
            source_name.rsplit_once('.')
                == Some((route.qualification.as_str(), route.name.as_str()))
        })
    }
}

/// Internal test request bound to the exact source overlay.
#[derive(Clone, Debug)]
pub(crate) struct LawTest {
    path: PathBuf,
    source: [u8; 32],
    result: Arc<Mutex<Option<LawObservation>>>,
    method_check: Option<Arc<MethodCheck>>,
}

#[derive(Debug)]
struct MethodCheck {
    calls: Vec<GeneratedMethodCall>,
    complete: AtomicBool,
}

impl PartialEq for LawTest {
    fn eq(&self, other: &Self) -> bool {
        self.path == other.path
            && self.source == other.source
            && Arc::ptr_eq(&self.result, &other.result)
    }
}

impl Eq for LawTest {}

impl LawTest {
    pub(crate) fn prepare(path: PathBuf, source: &mut String, instance: &str) -> io::Result<Self> {
        if instance.is_empty() || instance.len() > 4096 {
            return Err(unsupported("law instance exceeds the test request limits"));
        }
        let proof = format!("prove {LAW_TEST_PROOF} = {}\n", instance.trim());
        let check = SourceFile::new("<law test instance>", &proof).map_err(io::Error::other)?;
        if !crate::parser::is_single_law_test_proof(&check) {
            return Err(unsupported(
                "expected one law specialization without premises",
            ));
        }
        source.push('\n');
        source.push_str(&proof);
        Ok(Self {
            path,
            source: Sha256::digest(source.as_bytes()).into(),
            result: Arc::new(Mutex::new(None)),
            method_check: None,
        })
    }

    pub(crate) fn for_source(&self, path: &Path, source: &SourceFile) -> Option<Self> {
        (self.path == path
            && <[u8; 32]>::from(Sha256::digest(source.text().as_bytes())) == self.source)
            .then(|| self.clone())
    }

    pub(crate) fn expect_methods(
        path: PathBuf,
        source: &str,
        calls: Vec<GeneratedMethodCall>,
    ) -> Self {
        Self {
            path,
            source: Sha256::digest(source.as_bytes()).into(),
            result: Arc::new(Mutex::new(None)),
            method_check: Some(Arc::new(MethodCheck {
                calls,
                complete: AtomicBool::new(false),
            })),
        }
    }

    pub(crate) fn methods_checked(&self) -> bool {
        self.method_check
            .as_ref()
            .is_some_and(|check| check.complete.load(Ordering::Acquire))
    }

    pub(crate) fn authenticate_checked_source(
        &self,
        loaded: &crate::module::LoadedModule,
        checked: &crate::resolved::CheckedModule,
        identities: &HashMap<crate::module::ModuleId, crate::module::CanonicalModuleId>,
        work: &mut crate::types::TypeWorkBudget,
    ) -> io::Result<()> {
        if let Some(check) = &self.method_check {
            GeneratedMethodCall::verify_all(&check.calls, loaded, checked, identities, work)?;
            if check.complete.swap(true, Ordering::AcqRel) {
                return Err(unsupported("generated method receipt was already checked"));
            }
            return Ok(());
        }
        let mut result = self.result.lock().expect("law test observation lock");
        if let Some(observation) = result.as_mut()
            && !observation.selected_methods.is_empty()
        {
            let exhausted = || unsupported("law method route discovery exhausted");
            work.charge(observation.selected_methods.len())
                .map_err(|()| exhausted())?;
            let mut routes = Vec::new();
            routes
                .try_reserve_exact(observation.selected_methods.len())
                .map_err(|_| exhausted())?;
            for method in std::mem::take(&mut observation.selected_methods) {
                work.charge(loaded.surface().imports.len().saturating_mul(2))
                    .map_err(|()| exhausted())?;
                let types = observation
                    .operations
                    .get(&method.operation)
                    .ok_or_else(|| unsupported("checked law method operation is unavailable"))?;
                routes.push(Arc::new(LawMethodRoute::from_source(
                    method, types, loaded, identities, work,
                )?));
            }
            observation.method_routes = routes;
        }
        Ok(())
    }

    pub(super) fn record(&self, observation: LawObservation) {
        *self.result.lock().expect("law test observation lock") = Some(observation);
    }

    pub(crate) fn take_observation(&self) -> io::Result<LawObservation> {
        let observation = self
            .result
            .lock()
            .expect("law test observation lock")
            .take()
            .ok_or_else(|| unsupported("law test specialization is unavailable"))?;
        if !observation.selected_methods.is_empty() {
            return Err(unsupported("checked law method route receipt is missing"));
        }
        Ok(observation)
    }
}

// Use the actual source routes admitted for this property. Missing routes
// preserve opaque or private constructor access.
pub(crate) trait OracleNames {
    fn nominal(&self, id: NominalTypeId) -> Option<String>;
    fn constructor(&self, id: ConstructorId) -> Option<String>;
    fn operation(&self, _id: BinderId) -> Option<String> {
        None
    }
    fn method_operation(&self, _method: &LawMethodRoute) -> Option<String> {
        None
    }
}

#[derive(Clone)]
struct Variable {
    name: String,
    sort: Sort,
}

type Scope = HashMap<BinderId, Variable>;

struct Emitter<'a> {
    names: &'a dyn OracleNames,
    operations: HashMap<BinderId, Variable>,
    concrete_nested_operations: Option<&'a HashSet<BinderId>>,
    sorts: HashMap<Arc<Type>, Sort>,
    equalities: Vec<EqualityHelper>,
    remaining: usize,
    binder: usize,
}

struct EqualityHelper {
    ty: Arc<Type>,
    name: String,
    definition: String,
}

fn unsupported(detail: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, detail)
}

impl Emitter<'_> {
    fn collect_sorts(&mut self, sort: &Sort) -> io::Result<()> {
        self.charge(1)?;
        match sort {
            Sort::Unit | Sort::Bool | Sort::Int | Sort::Parameter(_) | Sort::Reference(_) => {}
            Sort::Tuple(items) => {
                for item in items {
                    self.collect_sorts(item)?;
                }
            }
            Sort::Data(owner, constructors) => {
                sort.charge_copy(|work| self.charge(work))?;
                if self
                    .sorts
                    .insert(Arc::clone(&owner.application), sort.clone())
                    .is_some()
                {
                    return Ok(());
                }
                for (_, payload) in constructors {
                    if let Some(payload) = payload {
                        self.collect_sorts(payload)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn charge(&mut self, bytes: usize) -> io::Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(bytes)
            .ok_or_else(|| unsupported("generated oracle exceeds its work limit"))?;
        Ok(())
    }

    fn entered(&mut self, depth: usize) -> io::Result<usize> {
        self.charge(1)?;
        if depth == AST_DEPTH_LIMIT {
            return Err(unsupported("generated oracle exceeds its depth limit"));
        }
        Ok(depth + 1)
    }

    fn fresh(&mut self) -> String {
        self.binder += 1;
        format!("specValue{}", self.binder)
    }

    fn type_source(&self, sort: &Sort, depth: usize) -> io::Result<String> {
        if depth == AST_DEPTH_LIMIT {
            return Err(unsupported("case sort exceeds its depth limit"));
        }
        match sort {
            Sort::Unit => Ok("Unit".into()),
            Sort::Bool => Ok("Bool".into()),
            Sort::Int => Ok("Int".into()),
            Sort::Tuple(items) => {
                let items = items
                    .iter()
                    .map(|item| self.type_source(item, depth + 1))
                    .collect::<io::Result<Vec<_>>>()?;
                Ok(format!("({})", items.join(", ")))
            }
            Sort::Data(data, _) | Sort::Reference(data) => {
                self.nominal_type(&data.application, depth + 1)
            }
            Sort::Parameter(_) => Err(unsupported("case requires a concrete sort")),
        }
    }

    fn nominal_type(&self, ty: &Type, depth: usize) -> io::Result<String> {
        if depth == AST_DEPTH_LIMIT {
            return Err(unsupported("case sort exceeds its depth limit"));
        }
        let mut arguments = Vec::new();
        let mut head = ty;
        while let Type::Application(function, argument) = head {
            arguments.push(self.nominal_type(argument, depth + 1)?);
            head = function;
        }
        if !arguments.is_empty() {
            arguments.reverse();
            return Ok(format!(
                "{}<{}>",
                self.nominal_type(head, depth + 1)?,
                arguments.join(", ")
            ));
        }
        match head {
            Type::Unit => Ok("Unit".into()),
            Type::Bool => Ok("Bool".into()),
            Type::Int => Ok("Int".into()),
            Type::Bytes => Ok("Bytes".into()),
            Type::String => Ok("String".into()),
            Type::Tuple(fields) => {
                let fields = fields
                    .iter()
                    .map(|field| self.nominal_type(field, depth + 1))
                    .collect::<io::Result<Vec<_>>>()?;
                Ok(format!("({})", fields.join(", ")))
            }
            Type::Nominal(id) => self
                .names
                .nominal(*id)
                .ok_or_else(|| unsupported("case nominal sort is unavailable")),
            Type::Function(argument, result) => Ok(format!(
                "({} -> {})",
                self.nominal_type(argument, depth + 1)?,
                self.nominal_type(result, depth + 1)?,
            )),
            _ => Err(unsupported("case type argument is unavailable")),
        }
    }

    fn term(&mut self, term: &Term, scope: &Scope, depth: usize) -> io::Result<(String, Sort)> {
        let depth = self.entered(depth)?;
        let (source, sort) = match term {
            Term::Variable(id) => {
                let variable = scope
                    .get(id)
                    .ok_or_else(|| unsupported("unbound variable in checked oracle"))?;
                (variable.name.clone(), variable.sort.clone())
            }
            Term::Unit => ("()".into(), Sort::Unit),
            Term::Bool(value) => (value.to_string(), Sort::Bool),
            Term::Int(value) => (integer_source(&value.to_string()), Sort::Int),
            Term::Tuple(items) => {
                let (terms, sorts): (Vec<_>, Vec<_>) = items
                    .iter()
                    .map(|item| self.term(item, scope, depth))
                    .collect::<io::Result<Vec<_>>>()?
                    .into_iter()
                    .unzip();
                (format!("({})", terms.join(", ")), Sort::Tuple(sorts))
            }
            Term::Block(bindings, result) => {
                self.charge(scope.len().saturating_add(bindings.len()))?;
                for variable in scope.values() {
                    self.charge(variable.name.len())?;
                    variable.sort.charge_copy(|work| self.charge(work))?;
                }
                let mut scope = scope.clone();
                let mut lines = Vec::new();
                for (pattern, sort, initializer) in bindings {
                    self.collect_sorts(sort)?;
                    let (initializer, _) = self.term(initializer, &scope, depth)?;
                    let pattern = self.pattern(pattern, sort, &mut scope, depth)?;
                    lines.push(format!("let {pattern} = {initializer}"));
                }
                let (result, sort) = self.term(result, &scope, depth)?;
                (format!("{{\n{}\n{result}\n}}", lines.join("\n")), sort)
            }
            Term::Match(subject, sort, arms) => {
                self.collect_sorts(sort)?;
                let (subject, _) = self.term(subject, scope, depth)?;
                let mut cases = String::new();
                let mut result = None;
                for (pattern, arm) in arms {
                    self.charge(scope.len())?;
                    for value in scope.values() {
                        self.charge(value.name.len())?;
                        value.sort.charge_copy(|work| self.charge(work))?;
                    }
                    let mut arm_scope = scope.clone();
                    let pattern = self.pattern(pattern, sort, &mut arm_scope, depth)?;
                    let (body, body_sort) = self.term(arm, &arm_scope, depth)?;
                    result.get_or_insert(body_sort);
                    self.charge(pattern.len().saturating_add(body.len()).saturating_add(5))?;
                    cases.push_str(&format!("{pattern} => {body}\n"));
                }
                let result = result.ok_or_else(|| unsupported("logical match needs a branch"))?;
                (format!("match {subject} {{\n{cases}}}"), result)
            }
            Term::Constructor(id, payload) => {
                let name = self
                    .names
                    .constructor(*id)
                    .ok_or_else(|| unsupported("constructor is unavailable in the test entry"))?;
                let source = if let Some(payload) = payload {
                    let (term, _) = self.term(payload, scope, depth)?;
                    format!("{name}({term})")
                } else {
                    name
                };
                let mut matching = self
                    .sorts
                    .values()
                    .filter(|sort| matches!(sort, Sort::Data(data, _) if data.owner == id.owner()));
                let sort = matching
                    .next()
                    .ok_or_else(|| unsupported("constructor has no available checked case sort"))?
                    .clone();
                if matching.next().is_some() {
                    return Err(unsupported(
                        "logical constructor needs a concrete sort annotation",
                    ));
                }
                (source, sort)
            }
            Term::Add(left, right) => {
                let (left, _) = self.term(left, scope, depth)?;
                let (right, _) = self.term(right, scope, depth)?;
                (format!("SpecInt.add(({left}, {right}))"), Sort::Int)
            }
            Term::Scale(factor, term) => {
                let (term, _) = self.term(term, scope, depth)?;
                (
                    format!(
                        "SpecInt.mul(({}, {term}))",
                        integer_source(&factor.to_string())
                    ),
                    Sort::Int,
                )
            }
            Term::Split(binder, argument) => {
                let sort = super::logic::split_result_sort(*binder)
                    .ok_or_else(|| unsupported("split needs its canonical identity"))?;
                self.collect_sorts(&sort)?;
                let (argument, _) = self.term(argument, scope, depth)?;
                (format!("SpecInt.split_base256({argument})"), sort)
            }
            Term::Defined(definition, argument) => {
                self.collect_sorts(&definition.argument_sort)?;
                self.collect_sorts(&definition.result_sort)?;
                let (argument, sort) = self.term(argument, scope, depth)?;
                if self
                    .concrete_nested_operations
                    .is_some_and(|operations| operations.contains(&definition.binder))
                {
                    let operation = self.operations.get(&definition.binder).ok_or_else(|| {
                        unsupported(
                            "a concrete nested law operation requires an exact executable route",
                        )
                    })?;
                    (
                        format!("{}({argument})", operation.name),
                        operation.sort.clone(),
                    )
                } else {
                    let mut local = Scope::new();
                    let pattern = self.pattern(&definition.parameter, &sort, &mut local, depth)?;
                    let (result, sort) = self.term(&definition.result, &local, depth)?;
                    (
                        format!("match {argument} {{\n{pattern} => {result}\n}}"),
                        sort,
                    )
                }
            }
            Term::AbstractOperation(operation, argument) => {
                let operation = self
                    .operations
                    .get(operation)
                    .ok_or_else(|| unsupported("oracle requires a concrete operation"))?
                    .clone();
                let (argument, _) = self.term(argument, scope, depth)?;
                (format!("{}({argument})", operation.name), operation.sort)
            }
        };
        self.charge(source.len())?;
        Ok((source, sort))
    }

    fn pattern(
        &mut self,
        pattern: &Pattern,
        sort: &Sort,
        scope: &mut Scope,
        depth: usize,
    ) -> io::Result<String> {
        let depth = self.entered(depth)?;
        let source = match (pattern, sort) {
            (Pattern::Binder(id), sort) => {
                let name = self.fresh();
                scope.insert(
                    *id,
                    Variable {
                        name: name.clone(),
                        sort: sort.clone(),
                    },
                );
                name
            }
            (Pattern::Wildcard, _) => "_".into(),
            (pattern, Sort::Reference(data)) => {
                let family = self
                    .sorts
                    .get(&data.application)
                    .cloned()
                    .ok_or_else(|| unsupported("recursive pattern family is unavailable"))?;
                self.pattern(pattern, &family, scope, depth)?
            }
            (Pattern::Unit, Sort::Unit) => "()".into(),
            (Pattern::Bool(value), Sort::Bool) => value.to_string(),
            (Pattern::Tuple(items), Sort::Tuple(sorts)) if items.len() == sorts.len() => {
                let mut fields = Vec::new();
                for (field, sort) in items.iter().zip(sorts) {
                    fields.push(self.pattern(field, sort, scope, depth)?);
                }
                format!("({})", fields.join(", "))
            }
            (Pattern::Constructor(id, payload), Sort::Data(_, constructors)) => {
                let (_, payload_sort) = constructors
                    .iter()
                    .find(|(constructor, _)| constructor == id)
                    .ok_or_else(|| unsupported("oracle pattern is outside the checked sort"))?;
                let constructor = self.names.constructor(*id).ok_or_else(|| {
                    unsupported("pattern constructor is unavailable in the test entry")
                })?;
                match (payload, payload_sort) {
                    (None, None) => constructor,
                    (Some(payload), Some(sort)) => {
                        let pattern = self.pattern(payload, sort, scope, depth)?;
                        format!("{constructor}({pattern})")
                    }
                    _ => {
                        return Err(unsupported(
                            "oracle pattern payload does not match the sort",
                        ));
                    }
                }
            }
            _ => {
                return Err(unsupported(
                    "oracle pattern does not match the checked sort",
                ));
            }
        };
        self.charge(source.len())?;
        Ok(source)
    }

    fn equal(&mut self, left: &str, right: &str, sort: &Sort, depth: usize) -> io::Result<String> {
        let depth = self.entered(depth)?;
        let source = match sort {
            Sort::Int => format!("SpecInt.equal(({left}, {right}))"),
            Sort::Unit => format!("match ({left}, {right}) {{\n((), ()) => true\n}}"),
            Sort::Bool => format!(
                "match ({left}, {right}) {{\n(true, true) => true\n(false, false) => true\n_ => false\n}}"
            ),
            Sort::Tuple(sorts) => {
                let name = self.tuple_equality_function(sort, sorts, depth)?;
                format!("{name}(({left}, {right}))")
            }
            Sort::Data(data, constructors) => {
                let name = self.equality_function(data, constructors, depth)?;
                format!("{name}(({left}, {right}))")
            }
            Sort::Parameter(_) => {
                return Err(unsupported("logical equality requires a concrete sort"));
            }
            Sort::Reference(data) => {
                let Some(Sort::Data(_, family)) = self.sorts.get(&data.application).cloned() else {
                    return Err(unsupported("recursive equality family is unavailable"));
                };
                let name = self.equality_function(data, &family, depth)?;
                format!("{name}(({left}, {right}))")
            }
        };
        self.charge(source.len())?;
        Ok(source)
    }

    fn reserve_equality(&mut self, ty: Arc<Type>) -> io::Result<(String, Option<usize>)> {
        if let Some(helper) = self.equalities.iter().find(|helper| helper.ty == ty) {
            return Ok((helper.name.clone(), None));
        }
        let index = self.equalities.len();
        let name = format!("specEqual{index}");
        self.charge(name.len())?;
        self.equalities.push(EqualityHelper {
            ty,
            name: name.clone(),
            definition: String::new(),
        });
        Ok((name, Some(index)))
    }

    fn set_equality_definition(&mut self, index: usize, definition: String) -> io::Result<()> {
        self.charge(definition.len())?;
        self.equalities[index].definition = definition;
        Ok(())
    }

    fn tuple_equality_function(
        &mut self,
        sort: &Sort,
        fields: &[Sort],
        depth: usize,
    ) -> io::Result<String> {
        let (name, index) = self.reserve_equality(Arc::new(sort.type_view()))?;
        let Some(index) = index else {
            return Ok(name);
        };
        let ty = self.type_source(sort, depth)?;
        let mut left_names = Vec::new();
        let mut right_names = Vec::new();
        let mut tests = Vec::new();
        for field in fields {
            let left = self.fresh();
            let right = self.fresh();
            tests.push(self.equal(&left, &right, field, depth)?);
            left_names.push(left);
            right_names.push(right);
        }
        let left_pattern = left_names.join(", ");
        let right_pattern = right_names.join(", ");
        let fields_equal = self.conjunction(tests, true)?;
        // Separate destructuring avoids asking ordinary coverage to expand both
        // sides at once when a tuple contains a recursive data value.
        let definition = format!(
            "{name} : ({ty}, {ty}) -> Bool\n{name} (left, right) = {{\n\
             let ({left_pattern}) = left\nlet ({right_pattern}) = right\n{fields_equal}\n}}\n"
        );
        self.set_equality_definition(index, definition)?;
        Ok(name)
    }

    fn equality_function(
        &mut self,
        data: &DataSort,
        constructors: &[(ConstructorId, Option<Box<Sort>>)],
        depth: usize,
    ) -> io::Result<String> {
        let (name, index) = self.reserve_equality(Arc::clone(&data.application))?;
        let Some(index) = index else {
            return Ok(name);
        };
        let ty = self.nominal_type(&data.application, depth)?;
        let mut arms = Vec::new();
        let mut branches = Vec::new();
        for (case_index, (id, payload)) in constructors.iter().enumerate() {
            let constructor = self.names.constructor(*id).ok_or_else(|| {
                unsupported("a constructor needed for logical equality is unavailable")
            })?;
            let case = format!("{name}Case{case_index}");
            let (left, right, argument_type, argument_pattern, argument, equal) =
                if let Some(sort) = payload {
                    let left = self.fresh();
                    let right = self.fresh();
                    let equal = self.equal(&left, &right, sort, depth)?;
                    (
                        format!("{constructor}({left})"),
                        format!("{constructor}({right})"),
                        format!("({}, {ty})", self.type_source(sort, depth)?),
                        format!("({left}, right)"),
                        format!("({left}, right)"),
                        equal,
                    )
                } else {
                    (
                        constructor.clone(),
                        constructor,
                        ty.clone(),
                        "right".into(),
                        "right".into(),
                        "true".into(),
                    )
                };
            let mut cases = vec![format!("{right} => {equal}")];
            for (other, payload) in constructors {
                if other == id {
                    continue;
                }
                let constructor = self.names.constructor(*other).ok_or_else(|| {
                    unsupported("a constructor needed for logical equality is unavailable")
                })?;
                let clause = if payload.is_some() {
                    format!("{constructor}(_) => false")
                } else {
                    format!("{constructor} => false")
                };
                self.charge(clause.len())?;
                cases.push(clause);
            }
            arms.push(format!("{left} => {case}({argument})"));
            branches.push(format!(
                "{case} : {argument_type} -> Bool\n\
                 {case} {argument_pattern} = match right {{\n{}\n}}\n",
                cases.join("\n")
            ));
        }
        let arms = arms.join("\n");
        let branches = branches.join("");
        let definition = format!(
            "{name} : ({ty}, {ty}) -> Bool\n{name} (left, right) = match left {{\n{arms}\n}}\n{branches}"
        );
        self.set_equality_definition(index, definition)?;
        Ok(name)
    }

    fn conjunction(&mut self, terms: Vec<String>, all: bool) -> io::Result<String> {
        let source = match terms.as_slice() {
            [] => all.to_string(),
            [term] => term.clone(),
            terms => {
                let pattern = vec![if all { "true" } else { "false" }; terms.len()].join(", ");
                let guards = terms.join(",\n");
                format!(
                    "match ({guards}) {{\n({pattern}) => {all}\n_ => {}\n}}",
                    !all
                )
            }
        };
        self.charge(source.len())?;
        Ok(source)
    }

    fn formula(
        &mut self,
        formula: &CheckedFormula,
        scope: &Scope,
        depth: usize,
    ) -> io::Result<String> {
        let depth = self.entered(depth)?;
        let source = match &formula.kind {
            Formula::Law(reference) => match **reference {},
            Formula::Boolean(term) => self.term(term, scope, depth)?.0,
            Formula::Compare(relation, left, right) => {
                let (left, sort) = self.term(left, scope, depth)?;
                let (right, _) = self.term(right, scope, depth)?;
                match relation {
                    Relation::Equal => self.equal(&left, &right, &sort, depth)?,
                    Relation::Less => format!("specIntLess(({left}, {right}))"),
                    Relation::LessEqual => format!("specIntAtMost(({left}, {right}))"),
                }
            }
            Formula::And(items) | Formula::Or(items) => {
                let terms = items
                    .iter()
                    .map(|item| self.formula(item, scope, depth))
                    .collect::<io::Result<_>>()?;
                self.conjunction(terms, matches!(&formula.kind, Formula::And(_)))?
            }
            Formula::Implies(left, right) => {
                let antecedent = self.formula(left, scope, depth)?;
                let consequent = self.formula(right, scope, depth)?;
                conditional(&antecedent, &consequent, "true")
            }
            Formula::Not(item) => conditional(&self.formula(item, scope, depth)?, "false", "true"),
            Formula::Forall(_, _) => {
                return Err(unsupported(
                    "oracle contains a residual universal quantifier",
                ));
            }
            Formula::Match(term, arms) => {
                let (subject, sort) = self.term(term, scope, depth)?;
                let mut cases = String::new();
                for (pattern, arm) in arms {
                    let mut arm_scope = scope.clone();
                    let pattern = self.pattern(pattern, &sort, &mut arm_scope, depth)?;
                    let body = self.formula(arm, &arm_scope, depth)?;
                    self.charge(pattern.len() + body.len() + 5)?;
                    cases.push_str(&format!("{pattern} => {body}\n"));
                }
                format!("match {subject} {{\n{cases}}}")
            }
        };
        self.charge(source.len())?;
        Ok(source)
    }
}

fn conditional(guard: &str, on_true: &str, on_false: &str) -> String {
    format!("match ({guard}) {{\ntrue => {on_true}\nfalse => {on_false}\n}}")
}

// Ordinary source keeps its unsigned literal grammar. Compute one fixed sign
// through the canonical machine conversion and multiply at mathematical Int.
const NEGATIVE_ONE: &str = "specMinusOne : Unit -> Int\n\
    specMinusOne () = match (SpecMachine.i32_from_int(0), SpecMachine.i32_from_int(1)) {\n\
    (SpecMachine.I32Converted(zero), SpecMachine.I32Converted(one)) => match SpecMachine.i32_sub((zero, one)) {\n\
    SpecMachine.I32Value(value) => SpecMachine.i32_to_int(value)\n\
    _ => 0\n}\n_ => 0\n}\n";

const ORDER: &str = "specIntLess : (Int, Int) -> Bool\n\
    specIntLess (left, right) = match SpecInt.split_base256(SpecInt.add((left, SpecInt.mul((specMinusOne(()), right))))) {\n\
    SpecInt.Negative => true\nSpecInt.Parts(_) => false\n}\n\
    specIntAtMost : (Int, Int) -> Bool\n\
    specIntAtMost (left, right) = match specIntLess((right, left)) {\n\
    true => false\nfalse => true\n}\n";

pub(crate) fn integer_source(value: &str) -> String {
    value.strip_prefix('-').map_or_else(
        || value.to_owned(),
        |magnitude| format!("SpecInt.mul((specMinusOne(()), {magnitude}))"),
    )
}

/// The interpreter and standalone wrappers can invoke the same case definition.
pub(crate) struct ContractOracle<'a> {
    argument_type: String,
    case_sort: Sort,
    definitions: String,
    guarded_subject: Option<(&'a SourceFile, BinderId)>,
    subject_bindings: Vec<ByteRange>,
    method_calls: Vec<GeneratedMethodCall>,
}

#[allow(
    clippy::type_complexity,
    reason = "the peeled binders and borrowed remainder form one logical cursor"
)]
fn leading_binders(
    mut formula: Option<&CheckedFormula>,
) -> io::Result<(Vec<(BinderId, Sort)>, Option<&CheckedFormula>)> {
    let mut binders = Vec::new();
    while let Some(Formula::Forall(next, body)) = formula.map(|formula| &formula.kind) {
        if next.len() > AST_DEPTH_LIMIT.saturating_sub(binders.len()) {
            return Err(unsupported(
                "property has too many leading universal binders",
            ));
        }
        binders.extend(next.iter().cloned());
        formula = Some(body);
    }
    Ok((binders, formula))
}

pub(crate) fn emit_contract_oracle<'a>(
    contract: &ContractSignature,
    subject: &str,
    guarded_subject: Option<(&'a SourceFile, BinderId)>,
    names: &dyn OracleNames,
) -> io::Result<ContractOracle<'a>> {
    let mut emitter = Emitter {
        names,
        operations: HashMap::new(),
        concrete_nested_operations: None,
        sorts: HashMap::new(),
        equalities: Vec::new(),
        remaining: OUTPUT_LIMIT,
        binder: 0,
    };
    emitter.collect_sorts(&contract.argument_sort)?;
    emitter.collect_sorts(&contract.result_sort)?;
    let result_type = emitter.type_source(&contract.result_sort, 0)?;
    let (pre_binders, requires) = leading_binders(contract.clauses.requires.as_ref())?;
    let (post_binders, ensures) = leading_binders(contract.clauses.ensures.as_ref())?;
    let mut variables = Scope::from([(
        contract.arg,
        Variable {
            name: "specArg".into(),
            sort: contract.argument_sort.clone(),
        },
    )]);
    let mut argument_fields = vec![contract.argument_sort.clone()];
    let mut argument_names = vec!["specArg".to_owned()];
    let requires_instantiation = !pre_binders.is_empty();
    let mut add_binders = |binders: Vec<(BinderId, Sort)>, variables: &mut Scope| {
        for (id, sort) in binders {
            let name = format!("specForall{}", argument_names.len());
            argument_names.push(name.clone());
            argument_fields.push(sort.clone());
            variables.insert(id, Variable { name, sort });
        }
    };
    let mut result_variables = variables.clone();
    add_binders(pre_binders, &mut variables);
    add_binders(post_binders, &mut result_variables);
    let (case_sort, argument_pattern) = if argument_names.len() == 1 {
        (contract.argument_sort.clone(), "specArg".to_owned())
    } else {
        (
            Sort::Tuple(argument_fields),
            format!("({})", argument_names.join(", ")),
        )
    };
    emitter.collect_sorts(&case_sort)?;
    let argument_type = emitter.type_source(&case_sort, 0)?;
    let precondition =
        requires.map_or_else(|| Ok("true".into()), |p| emitter.formula(p, &variables, 0))?;
    result_variables.insert(
        contract.result,
        Variable {
            name: "specResult".into(),
            sort: contract.result_sort.clone(),
        },
    );
    let postcondition = ensures.map_or_else(
        || Ok("true".into()),
        |p| emitter.formula(p, &result_variables, 0),
    )?;
    // A concrete witness can test a universal precondition. It cannot
    // authorize a call whose ordinary precondition quantifies over all values.
    let guarded_subject = if requires_instantiation {
        None
    } else {
        guarded_subject
    };
    let equalities = emitter
        .equalities
        .iter()
        .map(|helper| helper.definition.as_str())
        .collect::<String>();
    let mut definitions = format!(
        "{NEGATIVE_ONE}\n{ORDER}\n{equalities}\npub type SpecOutcome = SpecDiscard\n| SpecObserved((Bool, {result_type}))\n\
         specCase : {argument_type} -> SpecOutcome\n\
         specCase {argument_pattern} = match ({precondition}) {{\n\
         true => {{\nlet "
    );
    let start = definitions.len();
    definitions.push_str(&format!(
        "specResult = {subject}(specArg)\n\
         let specHolds = {postcondition}\nSpecObserved((specHolds, specResult))\n}}\n\
         false => SpecDiscard\n}}\n"
    ));
    emitter.charge(definitions.len())?;
    let subject_binding = binding_range(start, start + "specResult".len())?;
    Ok(ContractOracle {
        argument_type,
        case_sort,
        definitions,
        guarded_subject,
        subject_bindings: vec![subject_binding],
        method_calls: Vec::new(),
    })
}

fn binding_range(start: usize, end: usize) -> io::Result<ByteRange> {
    ByteRange::new(
        u32::try_from(start).map_err(io::Error::other)?,
        u32::try_from(end).map_err(io::Error::other)?,
    )
    .map_err(io::Error::other)
}

pub(crate) fn emit_law_oracle(
    law: &LawObservation,
    names: &dyn OracleNames,
) -> io::Result<ContractOracle<'static>> {
    let mut emitter = Emitter {
        names,
        operations: HashMap::new(),
        concrete_nested_operations: Some(&law.concrete_nested_operations),
        sorts: HashMap::new(),
        equalities: Vec::new(),
        remaining: OUTPUT_LIMIT,
        binder: 0,
    };
    let mut definitions = format!("{NEGATIVE_ONE}\n{ORDER}\n");
    let mut subject_bindings = Vec::new();
    let mut method_calls = Vec::new();
    emitter.charge(law.method_routes.len())?;
    let mut routes_by_operation = HashMap::new();
    routes_by_operation
        .try_reserve(law.method_routes.len())
        .map_err(|_| unsupported("generated law method route capacity exhausted"))?;
    for route in &law.method_routes {
        // Repeated references to the same exact monomorphic method share a wrapper.
        routes_by_operation.entry(route.operation).or_insert(route);
    }
    let mut operations: Vec<_> = law.operations.iter().collect();
    operations.sort_by_key(|(id, _)| **id);
    for (index, (&operation, (argument, result))) in operations.into_iter().enumerate() {
        emitter.collect_sorts(argument)?;
        emitter.collect_sorts(result)?;
        let method = routes_by_operation.get(&operation).copied();
        let subject = match method {
            Some(method) => names.method_operation(method),
            None => names.operation(operation),
        }
        .ok_or_else(|| {
            if law.concrete_nested_operations.contains(&operation) {
                unsupported("a concrete nested law operation requires an exact executable route")
            } else {
                unsupported("selected operation is unavailable in the test entry")
            }
        })?;
        let name = format!("specOperation{index}");
        let observed = format!("specCall{index}");
        let argument_type = emitter.type_source(argument, 0)?;
        let result_type = emitter.type_source(result, 0)?;
        definitions.push_str(&format!(
            "{name} : {argument_type} -> {result_type}\n{name} subjectInput = {{\nlet "
        ));
        let start = definitions.len();
        definitions.push_str(&format!("{observed} = "));
        let start_call = definitions.len();
        definitions.push_str(&subject);
        if let Some(method) = method {
            method_calls.push(GeneratedMethodCall {
                range: binding_range(start_call, definitions.len())?,
                route: Arc::clone(method),
            });
        }
        definitions.push_str(&format!("(subjectInput)\n{observed}\n}}\n"));
        subject_bindings.push(binding_range(start, start + observed.len())?);
        emitter.operations.insert(
            operation,
            Variable {
                name,
                sort: result.clone(),
            },
        );
    }
    let (binders, body) = leading_binders(Some(&law.proposition))?;
    let mut scope = Scope::new();
    for (id, sort, value) in &law.values {
        emitter.collect_sorts(sort)?;
        let (source, _) = emitter.term(value, &Scope::new(), 0)?;
        scope.insert(
            *id,
            Variable {
                name: source,
                sort: sort.clone(),
            },
        );
    }
    let mut parameters = Vec::new();
    let mut sorts = Vec::new();
    for (id, sort) in binders {
        let name = emitter.fresh();
        emitter.collect_sorts(&sort)?;
        scope.insert(
            id,
            Variable {
                sort: sort.clone(),
                name: name.clone(),
            },
        );
        parameters.push(name);
        sorts.push(sort);
    }
    let (case_sort, pattern) = match sorts.len() {
        0 => (Sort::Unit, "()".into()),
        1 => (sorts.remove(0), parameters.remove(0)),
        _ => (Sort::Tuple(sorts), format!("({})", parameters.join(", "))),
    };
    let argument_type = emitter.type_source(&case_sort, 0)?;
    let oracle = emitter.formula(body.expect("law has a proposition"), &scope, 0)?;
    let equalities = emitter
        .equalities
        .iter()
        .map(|helper| helper.definition.as_str())
        .collect::<String>();
    definitions.push_str(&format!(
        "{equalities}\npub type SpecOutcome = SpecDiscard\n| SpecObserved((Bool, Bool))\n\
         specCase : {argument_type} -> SpecOutcome\n\
         specCase {pattern} = {{\nlet specResult = {oracle}\nSpecObserved((specResult, specResult))\n}}\n"
    ));
    emitter.charge(definitions.len())?;
    Ok(ContractOracle {
        argument_type,
        case_sort,
        definitions,
        guarded_subject: None,
        subject_bindings,
        method_calls,
    })
}

/// A generated entry and its bound proof that the precondition guard came
/// from the exact selected subject's checked contract.
pub(crate) struct GeneratedProperty {
    source: String,
    guard: Option<TestGuard>,
    subject_bindings: Vec<ByteRange>,
    method_calls: Vec<GeneratedMethodCall>,
}

impl GeneratedProperty {
    pub(crate) fn source(&self) -> &str {
        &self.source
    }

    pub(crate) fn subject_bindings(&self) -> &[ByteRange] {
        &self.subject_bindings
    }

    pub(crate) fn into_parts(self) -> (String, Option<TestGuard>, Vec<GeneratedMethodCall>) {
        (self.source, self.guard, self.method_calls)
    }
}

impl ContractOracle<'_> {
    pub(crate) const fn case_sort(&self) -> &Sort {
        &self.case_sort
    }

    pub(crate) fn interpreter_entry(&self, prefix: &str) -> io::Result<GeneratedProperty> {
        let source = format!(
            "{prefix}{}\nmain : Unit -> ({} -> SpecOutcome)\nmain () = specCase\n",
            self.definitions, self.argument_type
        );
        self.seal(source, prefix.len())
    }

    #[cfg(all(test, target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
    pub(crate) fn concrete_entry(
        &self,
        prefix: &str,
        case_source: &str,
    ) -> io::Result<GeneratedProperty> {
        let source = format!(
            "{prefix}{}\nmain : Unit -> SpecOutcome\nmain () = specCase({case_source})\n",
            self.definitions
        );
        self.seal(source, prefix.len())
    }

    fn seal(&self, source: String, prefix_length: usize) -> io::Result<GeneratedProperty> {
        let guard = self
            .guarded_subject
            .map(|(defining_source, binder)| TestGuard::new(defining_source, binder, &source));
        let subject_bindings = self
            .subject_bindings
            .iter()
            .map(|range| {
                binding_range(
                    prefix_length + range.start() as usize,
                    prefix_length + range.end() as usize,
                )
            })
            .collect::<io::Result<_>>()?;
        let method_calls = self
            .method_calls
            .iter()
            .map(|call| {
                Ok::<_, io::Error>(GeneratedMethodCall {
                    range: binding_range(
                        prefix_length + call.range.start() as usize,
                        prefix_length + call.range.end() as usize,
                    )?,
                    route: Arc::clone(&call.route),
                })
            })
            .collect::<io::Result<_>>()?;
        Ok(GeneratedProperty {
            source,
            guard,
            subject_bindings,
            method_calls,
        })
    }
}
