module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weighted fourth-power bounds for finite sums -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_fourth_sum_bound {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hW : 0 < ∑ i ∈ s, w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, a i ^ 4 / w i ^ 3 := by
  let W := ∑ i ∈ s, w i
  let q : ι → ℝ := fun i => w i / W
  have hq : ∀ i ∈ s, 0 < q i := fun i hi => div_pos (hw i hi) hW
  have hqsum : ∑ i ∈ s, q i = 1 := by
    dsimp [q, W]
    rw [← Finset.sum_div, div_self hW.ne']
  have hj := (convexOn_rpow (p := (4 : ℝ)) (by norm_num)).map_sum_le
    (t := s) (w := q) (p := fun i => a i / q i) (fun i hi => (hq i hi).le) hqsum
    (fun i hi => show a i / q i ∈ Set.Ici (0 : ℝ) from div_nonneg (ha i hi) (hq i hi).le)
  simp only [smul_eq_mul, Real.rpow_ofNat] at hj
  have hleft : (∑ i ∈ s, q i * (a i / q i)) = ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hq i hi).ne']
  have hright : (∑ i ∈ s, q i * (a i / q i) ^ 4) = W ^ 3 * ∑ i ∈ s, a i ^ 4 / w i ^ 3 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [q]
    field_simp [(hw i hi).ne', hW.ne']
    <;> ring
  rwa [hleft, hright] at hj

theorem finite_geometric_sum_le {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hfix : 1 + r * B ≤ B) (n : ℕ) : (∑ j ∈ Finset.range n, r ^ j) ≤ B := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left ih hr]

theorem weighted_fourth_integral_sum_bound {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (w : ι → ℝ) (f : ι → Ω → ℂ)
    (hw : ∀ i ∈ s, 0 < w i) (hW : 0 < ∑ i ∈ s, w i)
    (hf : ∀ i ∈ s, Measurable (f i))
    (hi : ∀ i ∈ s, Integrable (fun x => ‖f i x‖ ^ 4) μ) :
    (∫ x, ‖∑ i ∈ s, f i x‖ ^ 4 ∂μ) ≤
      (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, (∫ x, ‖f i x‖ ^ 4 ∂μ) / w i ^ 3 := by
  have hpoint : ∀ x, ‖∑ i ∈ s, f i x‖ ^ 4 ≤
      (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, ‖f i x‖ ^ 4 / w i ^ 3 := by
    intro x
    have hn := norm_sum_le s (fun i => f i x)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 4
    exact hp.trans (weighted_fourth_sum_bound s w (fun i => ‖f i x‖) hw hW (fun _ _ => norm_nonneg _))
  have hri : Integrable (fun x => (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, ‖f i x‖ ^ 4 / w i ^ 3) μ := by
    apply Integrable.const_mul
    exact integrable_finset_sum s (fun i hiS => (hi i hiS).div_const _)
  have hli : Integrable (fun x => ‖∑ i ∈ s, f i x‖ ^ 4) μ := by
    apply hri.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖∑ i ∈ s, f i x‖ ^ 4)]
    exact hpoint x
  apply (integral_mono hli hri hpoint).trans_eq
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hiS
    exact integral_div _ _
  · intro i hiS
    exact (hi i hiS).div_const _

end EllipticLaw
