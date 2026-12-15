module

public import EllipticLaw.Section4.PlanarCenterAverages

/-! # Integrating the center penalty after bounded-cost rescaling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

theorem rescaledCenterLogPenalty_measurable (M : ℝ) (a : ι → ℂ) (r c : ι → ℝ) :
    Measurable (rescaledCenterLogPenalty M a r c) := by
  unfold rescaledCenterLogPenalty
  fun_prop

theorem rescaledCenterLogPenalty_nonneg {M : ℝ} (hM : 0 ≤ M) (a : ι → ℂ) (r c : ι → ℝ) (z : ℂ) :
    0 ≤ rescaledCenterLogPenalty M a r c z := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  exact Real.log_nonneg (by
    have hp : 0 ≤ M / (Real.exp (-(r i + c i)) * ‖z - a i‖ ^ 2) := div_nonneg hM (by positivity)
    linarith)

theorem rescaledCenterLogPenalty_integrable_bound [Nonempty ι] {M : ℝ} (hM : 0 ≤ M)
    (a : ι → ℂ) (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    IntegrableOn (rescaledCenterLogPenalty M a r c) E ∧
      (∫ z in E, rescaledCenterLogPenalty M a r c z) ≤
        ((volume : Measure ℂ).restrict E).real Set.univ *
          (rescalingCost r c + Real.log (1 + M)) + Real.pi := by
  have hAvg := averageCenterLogPenalty_integrable_bound hM a E
  have hUp := (integrable_const (rescalingCost r c)).add hAvg.1
  change Integrable (fun z => rescalingCost r c + averageCenterLogPenalty M a z) ((volume : Measure ℂ).restrict E) at hUp
  have hi : IntegrableOn (rescaledCenterLogPenalty M a r c) E :=
    hUp.mono_nonneg (rescaledCenterLogPenalty_measurable M a r c).aestronglyMeasurable
      (ae_of_all _ (rescaledCenterLogPenalty_nonneg hM a r c))
      (ae_of_all _ (rescaledCenterLogPenalty_pointwise_bound hM a r c hr hc))
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi hUp (rescaledCenterLogPenalty_pointwise_bound hM a r c hr hc)
  rw [integral_add (integrable_const _) hAvg.1, integral_const] at hh
  simp only [smul_eq_mul] at hh
  nlinarith [hAvg.2]

end EllipticLaw.Section4
