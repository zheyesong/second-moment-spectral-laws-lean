module

public import EllipticLaw.Section4.PhasePotentialContinuity
public import EllipticLaw.Appendix.WeakMeasureFromPotentials
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Sequences

/-! # Weak continuity of the phase-polynomial zero counting probability measure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def zeroProbabilityMeasure (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    ProbabilityMeasure ℂ := (zeroMeasure w a Y).toProbabilityMeasure

theorem zeroMeasure_bounded_test_tendsto_of_data_tendsto (w : PermutationPhases ι)
    {p : ℕ → (ι → ℂ) × Matrix ι ι ℂ} {p₀ : (ι → ℂ) × Matrix ι ι ℂ}
    (hp : Tendsto p atTop (nhds p₀)) (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ z, f z ∂zeroMeasure w (p n).1 (p n).2) atTop
      (nhds (∫ z, f z ∂zeroMeasure w p₀.1 p₀.2)) := by
  apply bounded_test_tendsto_of_local_potentials
    (fun n => zeroMeasure w (p n).1 (p n).2) (zeroMeasure w p₀.1 p₀.2)
    (fun n => ⟨phaseRootRadius w (p n).1 (p n).2, zeroMeasure_ae_root_norm_bound w (p n).1 (p n).2⟩)
    ⟨phaseRootRadius w p₀.1 p₀.2, zeroMeasure_ae_root_norm_bound w p₀.1 p₀.2⟩
    (fun n z => zeroMeasure_integrable w (p n).1 (p n).2 _)
    (fun z => zeroMeasure_integrable w p₀.1 p₀.2 _)
  intro r
  let E := Metric.closedBall (0 : ℂ) (r : ℝ)
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict E) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) (r : ℝ)).measure_lt_top.ne
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) E :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hlim := normalizedPhaseLog_local_L1_tendsto_of_data_tendsto w hp E hz2
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogPolynomial_eq_zeroMeasure_potential w (p n).1 (p n).2),
    ae_restrict_of_ae (ae_normalizedLogPolynomial_eq_zeroMeasure_potential w p₀.1 p₀.2)] with z h₁ h₂
  change |normalizedPhaseLog w (p n).1 (p n).2 z - normalizedPhaseLog w p₀.1 p₀.2 z| = _
  rw [show normalizedPhaseLog w (p n).1 (p n).2 z = _ from h₁,
    show normalizedPhaseLog w p₀.1 p₀.2 z = _ from h₂]
  rfl

theorem continuous_integral_zeroMeasure (w : PermutationPhases ι) (f : BoundedContinuousFunction ℂ ℝ) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => ∫ z, f z ∂zeroMeasure w p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro p p₀ hp
  exact zeroMeasure_bounded_test_tendsto_of_data_tendsto w hp f

theorem zeroProbabilityMeasure_continuous (w : PermutationPhases ι) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => zeroProbabilityMeasure w p.1 p.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  exact continuous_integral_zeroMeasure w f

theorem measurable_integral_zeroMeasure (w : PermutationPhases ι) (f : BoundedContinuousFunction ℂ ℝ) :
    Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => ∫ z, f z ∂zeroMeasure w p.1 p.2) :=
  (continuous_integral_zeroMeasure w f).measurable

end EllipticLaw.Section4
