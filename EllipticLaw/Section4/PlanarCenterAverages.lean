module

public import EllipticLaw.Section4.PlanarCenterPenalty
public import EllipticLaw.Section4.Rescaling

/-! # Center-uniform planar penalty averages and their rescaling cost -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

def averageCenterLogPenalty (M : ℝ) (a : ι → ℂ) (z : ℂ) : ℝ :=
  (∑ i, centerLogPenalty M (a i) z) / Fintype.card ι

theorem averageCenterLogPenalty_nonneg {M : ℝ} (hM : 0 ≤ M) (a : ι → ℂ) (z : ℂ) :
    0 ≤ averageCenterLogPenalty M a z :=
  div_nonneg (Finset.sum_nonneg (fun i _ => centerLogPenalty_nonneg hM (a i) z)) (Nat.cast_nonneg _)

theorem averageCenterLogPenalty_measurable (M : ℝ) (a : ι → ℂ) :
    Measurable (averageCenterLogPenalty M a) :=
  (Finset.measurable_sum _ (fun i _ => centerLogPenalty_measurable M (a i))).div_const _

theorem averageCenterLogPenalty_integrable_bound [Nonempty ι] {M : ℝ} (hM : 0 ≤ M)
    (a : ι → ℂ) (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    IntegrableOn (averageCenterLogPenalty M a) E ∧
      (∫ z in E, averageCenterLogPenalty M a z) ≤
        ((volume : Measure ℂ).restrict E).real Set.univ * Real.log (1 + M) + Real.pi := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => (centerLogPenalty_integrable_bound hM (a i) E).1)
  refine ⟨hi.div_const _, ?_⟩
  change (∫ z in E, (∑ i, centerLogPenalty M (a i) z) / (Fintype.card ι : ℝ)) ≤ _
  rw [integral_div, integral_finset_sum _ (fun i _ => (centerLogPenalty_integrable_bound hM (a i) E).1)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (centerLogPenalty_integrable_bound hM (a i) E).2)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mpr
  nlinarith

theorem log_rescaled_inverse_activity {M q b : ℝ} (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : 0 ≤ b) :
    Real.log (1 + M / (Real.exp (-b) * q)) ≤ b + Real.log (1 + M / q) := by
  have he : M / (Real.exp (-b) * q) = Real.exp b * (M / q) := by
    simp only [div_eq_mul_inv, mul_inv_rev, Real.exp_neg, inv_inv]
    ring
  rw [he]
  have hp : 0 ≤ M / q := div_nonneg hM hq
  have hExp : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hh := Real.log_le_log (by positivity : 0 < 1 + Real.exp b * (M / q))
    (show 1 + Real.exp b * (M / q) ≤ Real.exp b * (1 + M / q) by nlinarith)
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity : 1 + M / q ≠ 0), Real.log_exp] at hh
  exact hh

def rescaledCenterLogPenalty (M : ℝ) (a : ι → ℂ) (r c : ι → ℝ) (z : ℂ) : ℝ :=
  (∑ i, Real.log (1 + M / (Real.exp (-(r i + c i)) * ‖z - a i‖ ^ 2))) / Fintype.card ι

theorem rescaledCenterLogPenalty_pointwise_bound {M : ℝ} (hM : 0 ≤ M)
    (a : ι → ℂ) (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) (z : ℂ) :
    rescaledCenterLogPenalty M a r c z ≤ rescalingCost r c + averageCenterLogPenalty M a z := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_rescaled_inverse_activity hM (sq_nonneg ‖z - a i‖) (add_nonneg (hr i) (hc i)))
  have hd := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)
  simpa only [rescaledCenterLogPenalty, rescalingCost, rescalingTotal, averageCenterLogPenalty,
    centerLogPenalty, Finset.sum_add_distrib, add_div] using! hd

end EllipticLaw.Section4
