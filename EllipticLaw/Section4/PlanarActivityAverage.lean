module

public import EllipticLaw.Section4.PlanarActivityFloor

/-! # Averaging the planar activity-floor error over arbitrary diagonal centers -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

def activityFloorAverage (a : ι → ℂ) (t : ℝ) (z : ℂ) : ℝ :=
  (∑ i, activityFloorKernel t (a i) z) / (2 * Fintype.card ι)

theorem activityFloorAverage_nonneg (a : ι → ℂ) (t : ℝ) (z : ℂ) :
    0 ≤ activityFloorAverage a t z :=
  div_nonneg (Finset.sum_nonneg (fun i _ => activityFloorKernel_nonneg t (a i) z)) (by positivity)

theorem activityFloorAverage_measurable (a : ι → ℂ) (t : ℝ) : Measurable (activityFloorAverage a t) :=
  (Finset.measurable_sum _ (fun i _ => activityFloorKernel_measurable t (a i))).div_const _

theorem activityFloorAverage_local_bound [Nonempty ι] (a : ι → ℂ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (E : Set ℂ) :
    IntegrableOn (activityFloorAverage a t) E ∧ (∫ z in E, activityFloorAverage a t z) ≤ Real.pi * t / 2 := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => (activityFloorKernel_local_integral_bound ht ht1 (a i) E).1)
  refine ⟨hi.div_const _, ?_⟩
  change (∫ z in E, (∑ i, activityFloorKernel t (a i) z) / (2 * Fintype.card ι)) ≤ _
  rw [integral_div, integral_finset_sum _ (fun i _ => (activityFloorKernel_local_integral_bound ht ht1 (a i) E).1)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (activityFloorKernel_local_integral_bound ht ht1 (a i) E).2)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card ι)).mpr
  nlinarith

theorem ae_diagonalActivity_pos (a : ι → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, 0 < diagonalActivity a z i := by
  have hh : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ a i :=
    ae_all_iff.mpr (fun i => Measure.ae_ne (volume : Measure ℂ) (a i))
  filter_upwards [hh] with z hz
  intro i
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))

theorem log_max_activity_ratio {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    Real.log (max q t / q) = max 0 (Real.log (t / q)) := by
  by_cases hqt : q ≤ t
  · rw [max_eq_right hqt, max_eq_right (Real.log_nonneg ((one_le_div hq).mpr hqt))]
  · have htq : t ≤ q := (le_of_not_ge hqt)
    rw [max_eq_left htq, div_self hq.ne', Real.log_one,
      max_eq_left (Real.log_nonpos (div_nonneg ht.le hq.le) ((div_le_one hq).mpr htq))]

end EllipticLaw.Section4
