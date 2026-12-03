//! Cumulative compilation work admission and measured phase reports.
//!
//! These are cumulative charged units, including reservations, rather than CPU
//! time or bytes. Only the modular public driver selects these allowances.

#[cfg(test)]
use crate::module::ModuleGraph;
use crate::{source::SourceFile, types::TypeWorkBudget};

const SOURCE_PER_BYTE: usize = 10000;

/// Separate per-arena capacity from the already-paid canonical source size.
pub(crate) fn rewrite_total(bytes: usize) -> Result<usize, ()> {
    bytes.checked_mul(16).ok_or(())
}

/// Separate program-arena payload admission; standalone builders keep their cap.
pub(crate) fn primary_total(bytes: usize) -> Result<usize, ()> {
    bytes
        .checked_mul(12)
        .map(|total| total.max(crate::types::TYPE_WORK_LIMIT))
        .ok_or(())
}

/// Separate cumulative program resolution; standalone resolvers keep their cap.
pub(crate) fn resolution_total(bytes: usize) -> Result<usize, ()> {
    bytes
        .checked_mul(80)
        .map(|total| total.max(2 * crate::types::TYPE_WORK_LIMIT))
        .ok_or(())
}

fn source_total(bytes: usize) -> Result<usize, ()> {
    bytes.checked_mul(SOURCE_PER_BYTE).ok_or(())
}

fn phase_total(phase: CompilationPhase, bytes: usize) -> Result<usize, ()> {
    let total = match phase {
        CompilationPhase::SourceChecking => source_total(bytes),
        CompilationPhase::FinalElaboration => bytes.checked_mul(800).ok_or(()),
        CompilationPhase::IndependentCore => bytes.checked_mul(25000).ok_or(()),
    }?;
    Ok(total)
}

fn size_sources<'a>(
    sources: impl Iterator<Item = &'a SourceFile>,
    phase: CompilationPhase,
    work: &mut TypeWorkBudget,
) -> Result<(usize, usize), ()> {
    work.charge(1)?;
    let mut bytes = 0usize;
    for source in sources {
        work.charge(1)?;
        bytes = bytes.checked_add(source.text().len()).ok_or(())?;
    }
    Ok((phase_total(phase, bytes)?, bytes))
}

#[cfg(test)]
pub(crate) fn source_work(graph: &ModuleGraph) -> Result<(TypeWorkBudget, usize), ()> {
    // The loader has already admitted one source per canonical module. Aliases
    // and repeated import edges do not add modules or size credit here.
    source_work_for_sources(graph.modules().iter().map(|module| module.source()))
}

pub(crate) fn source_work_for_sources<'a>(
    sources: impl ExactSizeIterator<Item = &'a SourceFile>,
) -> Result<(TypeWorkBudget, usize), ()> {
    let bootstrap = sources.len().checked_add(1).ok_or(())?;
    let mut work = TypeWorkBudget::with_limit(bootstrap);
    let (total, bytes) = size_sources(sources, CompilationPhase::SourceChecking, &mut work)?;
    work.finish_sizing(total)?;
    Ok((work, bytes))
}

/// Resident-input work budget floor for per-module checking (`AD-0019`).
pub const MODULAR_CHECK_FLOOR: usize = 65_536;
/// Calibrated per-byte coefficient for per-module checking (`S_M + B_imports`).
/// Matches `AD-0013`'s `SourceChecking` coefficient (`10_000`) while exceeding
/// the 25% reserve over the 13-fixture corpus peak (`16.993 units/byte`).
pub const MODULAR_CHECK_PER_BYTE: usize = 10_000;
/// Resident-input work budget floor for producer Core validation (`AD-0019`).
pub const MODULAR_CORE_FLOOR: usize = 65_536;
/// Calibrated per-byte coefficient for producer Core validation (`S_M + B_imports`).
/// Matches `AD-0013`'s `IndependentCore` coefficient (`25_000`) while exceeding
/// the 25% reserve over the 13-fixture corpus peak (`55.615 units/byte`).
pub const MODULAR_CORE_PER_BYTE: usize = 25_000;
/// Calibrated per-byte coefficient for untrusted container section decoding (`B_section`).
/// Conservative integer choice above the 25% reserve (`ceil(1.25 * 1.211) = 2`)
/// measured across the 13-fixture corpus slice (`AD-0019` / `AD-0013`).
pub const SECTION_DECODE_PER_BYTE: usize = 32;
/// Resident-input work budget floor for summary-only fast-path linking (`AD-0019`).
pub const FAST_LINK_FLOOR: usize = 65_536;
/// Calibrated per-byte coefficient for summary-only fast-path linking (`B_summaries`).
/// Conservative integer choice above the 25% reserve (`ceil(1.25 * 0.104) = 1`)
/// measured across the 13-fixture corpus slice (`AD-0019` / `AD-0013`).
pub const FAST_LINK_PER_BYTE: usize = 64;

fn size_resident_module_work(
    source_bytes: usize,
    import_summary_bytes: impl ExactSizeIterator<Item = usize>,
    floor: usize,
    per_byte: usize,
) -> Result<(TypeWorkBudget, usize), ()> {
    let bootstrap = import_summary_bytes.len().checked_add(2).ok_or(())?;
    let mut work = TypeWorkBudget::with_limit(bootstrap);
    work.charge(1)?;
    let mut total_bytes = source_bytes;
    for summary_bytes in import_summary_bytes {
        work.charge(1)?;
        total_bytes = total_bytes.checked_add(summary_bytes).ok_or(())?;
    }
    work.charge(1)?;
    let scaled = total_bytes.checked_mul(per_byte).ok_or(())?;
    let total = scaled.max(floor);
    work.finish_sizing(total)?;
    Ok((work, total_bytes))
}

/// Sizes per-module checking work from resident module source UTF-8 bytes `S_M`
/// plus direct imported verified summary bytes `B_imports`:
/// `max(FLOOR, k_check * (S_M + B_imports))`, with a paid census, checked
/// arithmetic, and no refills (`AD-0019`).
pub(crate) fn modular_checking_work(
    source_bytes: usize,
    import_summary_bytes: impl ExactSizeIterator<Item = usize>,
) -> Result<(TypeWorkBudget, usize), ()> {
    size_resident_module_work(
        source_bytes,
        import_summary_bytes,
        MODULAR_CHECK_FLOOR,
        MODULAR_CHECK_PER_BYTE,
    )
}

/// Sizes producer-side module Core validation work from resident module source
/// UTF-8 bytes `S_M` plus direct imported verified summary bytes `B_imports`:
/// `max(FLOOR, k_core * (S_M + B_imports))`, with a paid census, checked
/// arithmetic, and no refills (`AD-0019`).
pub(crate) fn modular_producer_core_work(
    source_bytes: usize,
    import_summary_bytes: impl ExactSizeIterator<Item = usize>,
) -> Result<(TypeWorkBudget, usize), ()> {
    size_resident_module_work(
        source_bytes,
        import_summary_bytes,
        MODULAR_CORE_FLOOR,
        MODULAR_CORE_PER_BYTE,
    )
}

/// Sizes untrusted container section decoding work strictly linearly in actual
/// resident encoded section bytes `B_section`: `k_decode * B_section`, with no
/// floor, checked overflow, and no refills (`AD-0019`).
pub(crate) fn section_decode_work(section_bytes: usize) -> Result<TypeWorkBudget, ()> {
    let total = section_bytes
        .checked_mul(SECTION_DECODE_PER_BYTE)
        .ok_or(())?;
    Ok(TypeWorkBudget::with_limit(total))
}

/// Sizes summary-only fast-path linking work from resident summary bytes across
/// the linked graph: `max(FLOOR, k_link * B_summaries)`, with a paid census,
/// checked arithmetic, and no refills (`AD-0019`).
pub(crate) fn fast_path_link_work(
    summary_bytes: impl ExactSizeIterator<Item = usize>,
) -> Result<(TypeWorkBudget, usize), ()> {
    if summary_bytes.len() == 0 {
        return Err(());
    }
    let bootstrap = summary_bytes.len().checked_add(1).ok_or(())?;
    let mut work = TypeWorkBudget::with_limit(bootstrap);
    work.charge(1)?;
    let mut total_bytes = 0usize;
    for bytes in summary_bytes {
        work.charge(1)?;
        total_bytes = total_bytes.checked_add(bytes).ok_or(())?;
    }
    let scaled = total_bytes.checked_mul(FAST_LINK_PER_BYTE).ok_or(())?;
    let total = scaled.max(FAST_LINK_FLOOR);
    work.finish_sizing(total)?;
    Ok((work, total_bytes))
}

pub(crate) fn resident_phase_work(
    phase: CompilationPhase,
    sources: &[&SourceFile],
) -> Result<(TypeWorkBudget, usize), ()> {
    // The public driver supplies the canonical loaded closure, including
    // builtins, once. Each phase pays its own resident-length census.
    let mut work = TypeWorkBudget::with_limit(sources.len().checked_add(1).ok_or(())?);
    let (total, bytes) = size_sources(sources.iter().copied(), phase, &mut work)?;
    work.finish_sizing(total)?;
    Ok((work, bytes))
}

/// An independently accounted compilation phase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompilationPhase {
    /// Checking the complete dependency-ordered source graph.
    SourceChecking,
    /// Applying checked preparations and lowering the linked graph, including zonking.
    FinalElaboration,
    /// Independently authenticating the final modular Core program.
    IndependentCore,
}

impl CompilationPhase {
    /// The historical calibration reference, rounded to 65,536 charged units.
    /// The modular public driver instead uses its resident-source allowances.
    #[must_use]
    pub const fn budget(self) -> usize {
        match self {
            Self::SourceChecking => 1_245_184,
            Self::FinalElaboration => 393_216,
            Self::IndependentCore => 1_638_400,
        }
    }

    /// The historical calibrated stopping reference, including its 10% margin.
    /// Input-derived public-driver totals do not receive this extra margin.
    #[must_use]
    pub const fn hard_limit(self) -> usize {
        self.budget() + self.budget() / 10
    }

    /// Reports the measured cost without granting checking or Core authority.
    #[must_use]
    pub const fn assess(self, used: usize) -> PhaseCost {
        PhaseCost {
            phase: self,
            used,
            completed: true,
            allowance: None,
        }
    }

    pub(crate) const fn assess_with_allowance(self, used: usize, allowance: usize) -> PhaseCost {
        let mut cost = self.assess(used);
        cost.allowance = Some(allowance);
        cost
    }
}

/// The relationship between measured work and its calibrated allowance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkAssessment {
    /// Completed work fits the nominal calibrated budget.
    WithinBudget,
    /// A deficit of at most 10% is accepted and remains an optimization target.
    AcceptedDeficit {
        /// Charged units above the nominal budget.
        units: usize,
    },
    /// The measured work exceeds the hard stopping allowance.
    OutsideAllowance {
        /// Charged units above the nominal budget.
        units: usize,
    },
}

/// One measured cumulative ledger; no physical-cost conversion is implied.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PhaseCost {
    /// Whether the owning phase completed; failed phases retain partial charges.
    pub completed: bool,
    /// The ledger's owning phase.
    pub phase: CompilationPhase,
    /// Actual charged units, including reserved work.
    pub used: usize,
    /// The actual input-derived total, when this phase uses one. It has no
    /// additional calibrated deficit allowance.
    pub allowance: Option<usize>,
}

impl PhaseCost {
    /// Derives the explicit assessment from the single recorded charged count.
    #[must_use]
    pub const fn assessment(self) -> WorkAssessment {
        if let Some(allowance) = self.allowance {
            return if self.used <= allowance {
                WorkAssessment::WithinBudget
            } else {
                WorkAssessment::OutsideAllowance {
                    units: self.used - allowance,
                }
            };
        }
        if self.used <= self.phase.budget() {
            WorkAssessment::WithinBudget
        } else if self.used <= self.phase.hard_limit() {
            WorkAssessment::AcceptedDeficit {
                units: self.used - self.phase.budget(),
            }
        } else {
            WorkAssessment::OutsideAllowance {
                units: self.used - self.phase.budget(),
            }
        }
    }

    pub(crate) const fn incomplete(mut self) -> Self {
        self.completed = false;
        self
    }

    /// Whether this observation identifies work for future optimization.
    #[must_use]
    pub const fn optimization_target(self) -> bool {
        matches!(self.assessment(), WorkAssessment::AcceptedDeficit { .. })
    }
}

/// Observed phase measurements returned by the public modular driver.
///
/// These do not include separate builder, rewrite, constraint, syntax or runtime
/// budgets, nor CPU or peak RSS. Absent fields were not observed by this run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CompilationWork {
    /// Complete source checking, including the closed-entry check.
    pub source_checking: Option<PhaseCost>,
    /// Final elaborator work, excluding earlier linked-interface provider preparation
    /// and separate builder-owned work.
    pub final_elaboration: Option<PhaseCost>,
    /// Complete independent modular Core validation.
    pub independent_core: Option<PhaseCost>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_census_retains_the_paid_ledger_for_each_admitted_source() {
        let first = SourceFile::new("first.ash", "main : Unit -> Int\nmain () = 42\n").unwrap();
        let second =
            SourceFile::new("second.ash", "pub value : Unit -> Int\nvalue () = 1\n").unwrap();
        let bytes = first.text().len() + second.text().len();
        let (work, actual_bytes) =
            resident_phase_work(CompilationPhase::SourceChecking, &[&first, &second]).unwrap();
        assert_eq!(actual_bytes, bytes);
        assert_eq!((work.used(), work.limit()), (3, 10_000 * bytes));
        let (staged_work, staged_bytes) =
            source_work_for_sources([&first, &second].into_iter()).unwrap();
        assert_eq!(staged_bytes, actual_bytes);
        assert_eq!(
            (staged_work.used(), staged_work.limit()),
            (work.used(), work.limit())
        );
        assert!(source_work_for_sources(std::iter::empty()).is_err());
        assert!(resident_phase_work(CompilationPhase::SourceChecking, &[]).is_err());
        assert!(source_total(usize::MAX / 10_000 + 1).is_err());
    }

    #[test]
    fn rewrite_gas_uses_the_paid_size_and_checked_scalar_total() {
        let source = SourceFile::new("rewrite-gas.ash", "main () = ()\n").unwrap();
        let (source_work, bytes) =
            resident_phase_work(CompilationPhase::SourceChecking, &[&source]).unwrap();
        assert_eq!(bytes, source.text().len());
        assert_eq!(
            (source_work.used(), source_work.limit()),
            (2, 10000 * bytes)
        );
        assert_eq!(primary_total(0), Ok(crate::types::TYPE_WORK_LIMIT));
        let floor = crate::types::TYPE_WORK_LIMIT;
        assert_eq!(primary_total(floor / 12), Ok(floor));
        let first_scaled = floor / 12 + 1;
        assert_eq!(primary_total(first_scaled), Ok(12 * first_scaled));
        assert_eq!(primary_total(398_678), Ok(4_784_136));
        assert!(primary_total(usize::MAX / 12 + 1).is_err());
        let resolution_floor = 2 * floor;
        assert_eq!(resolution_total(0), Ok(resolution_floor));
        assert_eq!(
            resolution_total(resolution_floor / 80),
            Ok(resolution_floor)
        );
        assert_eq!(
            resolution_total(resolution_floor / 80 + 1),
            Ok(resolution_floor + 80)
        );
        assert_eq!(resolution_total(11_791), Ok(943_280));
        assert!(resolution_total(usize::MAX / 80 + 1).is_err());
        let mut resolution = TypeWorkBudget::with_limit(resolution_total(bytes).unwrap());
        resolution.charge(resolution.remaining()).unwrap();
        assert!(resolution.charge(1).is_err());
        let mut primary = TypeWorkBudget::with_limit(primary_total(bytes).unwrap());
        primary.charge(primary.remaining()).unwrap();
        assert!(primary.charge(1).is_err());
        assert_eq!(rewrite_total(bytes), Ok(16 * bytes));
        assert_eq!(rewrite_total(0), Ok(0));
        assert!(rewrite_total(usize::MAX / 16 + 1).is_err());
        let mut rewrite = TypeWorkBudget::with_limit(rewrite_total(bytes).unwrap());
        rewrite.charge(rewrite.remaining()).unwrap();
        assert!(rewrite.charge(1).is_err());
        assert_eq!(source_work.used(), 2);
    }

    #[test]
    fn resident_phase_gas_pays_census_and_preserves_exact_total() {
        let source = SourceFile::new("phase.ash", "main : Unit -> Int\nmain () = 42\n").unwrap();
        for (phase, coefficient) in [
            (CompilationPhase::FinalElaboration, 800),
            (CompilationPhase::IndependentCore, 25000),
        ] {
            let total = coefficient * source.text().len();
            let (fresh, bytes) = resident_phase_work(phase, &[&source]).unwrap();
            assert_eq!(bytes, source.text().len());
            assert_eq!((fresh.used(), fresh.limit()), (2, total));
            assert!(resident_phase_work(phase, &[]).is_err());
            assert!(phase_total(phase, usize::MAX / coefficient + 1).is_err());
            for prefix in [0, 11, 150] {
                let mut short = TypeWorkBudget::with_limit(prefix + 1);
                short.charge(prefix).unwrap();
                assert!(size_sources(std::iter::once(&source), phase, &mut short).is_err());
                assert_eq!(short.used(), prefix + 1);
                for _ in 0..2 {
                    let mut exact = TypeWorkBudget::with_limit(prefix + 2);
                    exact.charge(prefix).unwrap();
                    assert_eq!(
                        size_sources(std::iter::once(&source), phase, &mut exact),
                        Ok((total, source.text().len()))
                    );
                    exact.finish_sizing(total).unwrap();
                    assert_eq!((exact.used(), exact.limit()), (prefix + 2, total));
                    exact.charge(exact.remaining()).unwrap();
                    assert!(exact.charge(1).is_err());
                    assert_eq!(
                        phase.assess_with_allowance(total + 1, total).assessment(),
                        WorkAssessment::OutsideAllowance { units: 1 }
                    );
                }
            }
        }
    }

    #[test]
    fn source_gas_is_paid_carried_checked_and_has_no_extra_ten_percent() {
        let source = SourceFile::new("source.ash", "main : Unit -> Int\nmain () = 42\n").unwrap();
        let total = source.text().len() * 10000;
        assert!(source_total(usize::MAX / 10000 + 1).is_err());
        let mut empty = TypeWorkBudget::with_limit(1);
        assert_eq!(
            size_sources(
                std::iter::empty(),
                CompilationPhase::SourceChecking,
                &mut empty
            ),
            Ok((0, 0))
        );
        assert!(empty.finish_sizing(0).is_err());
        for prefix in [0, 11] {
            let mut short = TypeWorkBudget::with_limit(prefix + 1);
            short.charge(prefix).unwrap();
            assert!(
                size_sources(
                    std::iter::once(&source),
                    CompilationPhase::SourceChecking,
                    &mut short
                )
                .is_err()
            );
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + 2);
                exact.charge(prefix).unwrap();
                assert_eq!(
                    size_sources(
                        std::iter::once(&source),
                        CompilationPhase::SourceChecking,
                        &mut exact
                    ),
                    Ok((total, source.text().len()))
                );
                exact.finish_sizing(total).unwrap();
                assert_eq!((exact.used(), exact.limit()), (prefix + 2, total));
                exact.charge(exact.remaining()).unwrap();
                assert!(exact.charge(1).is_err());
                assert_eq!(
                    CompilationPhase::SourceChecking
                        .assess_with_allowance(total + 1, total)
                        .assessment(),
                    WorkAssessment::OutsideAllowance { units: 1 }
                );
            }
        }
    }

    #[test]
    fn calibrated_admission_reports_exact_margin_and_first_refused_unit() {
        for phase in [
            CompilationPhase::SourceChecking,
            CompilationPhase::FinalElaboration,
            CompilationPhase::IndependentCore,
        ] {
            assert_eq!(
                phase.assess(phase.budget()).assessment(),
                WorkAssessment::WithinBudget
            );
            let first = phase.assess(phase.budget() + 1);
            assert_eq!(
                first.assessment(),
                WorkAssessment::AcceptedDeficit { units: 1 }
            );
            assert!(first.optimization_target());
            let last = phase.assess(phase.hard_limit());
            assert_eq!(
                last.assessment(),
                WorkAssessment::AcceptedDeficit {
                    units: phase.budget() / 10
                }
            );
            let refused = phase.assess(phase.hard_limit() + 1);
            assert_eq!(
                refused.assessment(),
                WorkAssessment::OutsideAllowance {
                    units: phase.budget() / 10 + 1
                }
            );
            assert!(!refused.optimization_target());
            assert!(matches!(
                phase.assess(usize::MAX).assessment(),
                WorkAssessment::OutsideAllowance { .. }
            ));
            let mut work = crate::types::TypeWorkBudget::with_limit(phase.hard_limit());
            work.charge(phase.hard_limit()).unwrap();
            assert_eq!(work.charge(1), Err(()));
            assert_eq!(work.charge(usize::MAX), Err(()));
            assert_eq!(work.used(), phase.hard_limit());
        }
    }

    #[test]
    fn ad0019_resident_input_budgets_pay_census_apply_floor_and_refuse_overflow() {
        let (mut check_small, bytes_small) = modular_checking_work(1, [2].into_iter()).unwrap();
        assert_eq!(bytes_small, 3);
        assert_eq!(
            (check_small.used(), check_small.limit()),
            (3, MODULAR_CHECK_FLOOR)
        );
        check_small.charge(check_small.remaining()).unwrap();
        assert!(check_small.charge(1).is_err());

        let (check_scaled, bytes_scaled) =
            modular_checking_work(100, [50, 50].into_iter()).unwrap();
        assert_eq!(bytes_scaled, 200);
        assert_eq!(
            (check_scaled.used(), check_scaled.limit()),
            (4, 200 * MODULAR_CHECK_PER_BYTE)
        );
        assert!(
            modular_checking_work(usize::MAX / MODULAR_CHECK_PER_BYTE + 1, std::iter::empty())
                .is_err()
        );

        let (core_small, core_bytes) = modular_producer_core_work(1, std::iter::empty()).unwrap();
        assert_eq!(core_bytes, 1);
        assert_eq!(
            (core_small.used(), core_small.limit()),
            (2, MODULAR_CORE_FLOOR)
        );
        let (core_scaled, _) = modular_producer_core_work(10, [10].into_iter()).unwrap();
        assert_eq!(core_scaled.limit(), 20 * MODULAR_CORE_PER_BYTE);
        assert!(
            modular_producer_core_work(usize::MAX / MODULAR_CORE_PER_BYTE + 1, std::iter::empty())
                .is_err()
        );

        let mut decode_zero = section_decode_work(0).unwrap();
        assert_eq!((decode_zero.used(), decode_zero.limit()), (0, 0));
        assert!(decode_zero.charge(1).is_err());
        let decode_nonzero = section_decode_work(512).unwrap();
        assert_eq!(decode_nonzero.limit(), 512 * SECTION_DECODE_PER_BYTE);
        assert!(section_decode_work(usize::MAX / SECTION_DECODE_PER_BYTE + 1).is_err());

        assert!(fast_path_link_work(std::iter::empty()).is_err());
        let (link_small, link_bytes) = fast_path_link_work([100, 200].into_iter()).unwrap();
        assert_eq!(link_bytes, 300);
        assert_eq!(
            (link_small.used(), link_small.limit()),
            (3, FAST_LINK_FLOOR)
        );
        let (link_scaled, scaled_bytes) = fast_path_link_work([2_000, 3_000].into_iter()).unwrap();
        assert_eq!(scaled_bytes, 5_000);
        assert_eq!(link_scaled.limit(), 5_000 * FAST_LINK_PER_BYTE);
        assert!(fast_path_link_work([usize::MAX / FAST_LINK_PER_BYTE + 1].into_iter()).is_err());
    }
}
