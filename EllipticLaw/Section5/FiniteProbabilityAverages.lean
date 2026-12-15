module

public import EllipticLaw.Section5.CircularRadiusLaws

/-! # Actual equally weighted finite probability mixtures -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def finiteMeasureAverage (μ : ι → ProbabilityMeasure ℂ) : Measure ℂ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, (μ i : Measure ℂ)

theorem finiteMeasureAverage_probability (μ : ι → ProbabilityMeasure ℂ) :
    IsProbabilityMeasure (finiteMeasureAverage μ) := by
  constructor
  rw [finiteMeasureAverage, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero (α := ι))
    (ENNReal.natCast_ne_top _)

def finiteProbabilityAverage (μ : ι → ProbabilityMeasure ℂ) : ProbabilityMeasure ℂ :=
  ⟨finiteMeasureAverage μ, finiteMeasureAverage_probability μ⟩

theorem finiteProbabilityAverage_integral (μ : ι → ProbabilityMeasure ℂ) (f : ℂ → ℝ)
    (hf : ∀ i, Integrable f (μ i)) :
    (∫ w, f w ∂(finiteProbabilityAverage μ)) =
      (∑ i, ∫ w, f w ∂(μ i)) / (Fintype.card ι : ℝ) := by
  change (∫ w, f w ∂finiteMeasureAverage μ) = _
  rw [finiteMeasureAverage, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => hf i)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv]
  ring

theorem finiteProbabilityAverage_ae_norm_le (μ : ι → ProbabilityMeasure ℂ) {B : ℝ}
    (hμ : ∀ i, ∀ᵐ w ∂(μ i : Measure ℂ), ‖w‖ ≤ B) :
    ∀ᵐ w ∂(finiteProbabilityAverage μ : Measure ℂ), ‖w‖ ≤ B := by
  change ∀ᵐ w ∂finiteMeasureAverage μ, ‖w‖ ≤ B
  unfold finiteMeasureAverage
  apply Measure.ae_smul_measure
  exact ae_finsetSum_measure_iff.mpr (fun i _ => hμ i)

end EllipticLaw.Section5
