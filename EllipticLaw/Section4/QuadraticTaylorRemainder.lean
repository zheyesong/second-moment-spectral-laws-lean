module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # A uniform cubic remainder for compactly supported smooth planar tests -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def quadraticTaylorPolynomial (f : ℂ → ℝ) (x h : ℂ) : ℝ :=
  f x + fderiv ℝ f x h + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ => h)

theorem quadraticTaylor_remainder_identity (f : ℂ → ℝ) (hf : ContDiff ℝ 3 f) (x h : ℂ) :
    f (x + h) - quadraticTaylorPolynomial f x h = (1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
        iteratedFDeriv ℝ 3 f (x + t • h) (fun _ => h) := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := h) (n := 2)
    (fun t _ => hf.contDiffAt)
  norm_num [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    smul_eq_mul] at ht
  unfold quadraticTaylorPolynomial
  simp only [Complex.real_smul, Nat.reduceAdd] at *
  linarith

theorem quadraticTaylor_remainder_bound (f : ℂ → ℝ) (hf : ContDiff ℝ 3 f)
    (B : ℝ) (hB : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B) (x h : ℂ) :
    |f (x + h) - quadraticTaylorPolynomial f x h| ≤ (B / 2) * ‖h‖ ^ 3 := by
  have hInt : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 *
      iteratedFDeriv ℝ 3 f (x + t • h) (fun _ => h)‖ ≤ B * ‖h‖ ^ 3 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := B * ‖h‖ ^ 3)
      (f := fun t => (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + t • h) (fun _ => h))
    simp only [sub_zero, abs_one, mul_one] at hh
    apply hh
    intro t ht
    have ht' : 0 < t ∧ t ≤ 1 := by simpa only [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] using ht
    have hs : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have hd := (iteratedFDeriv ℝ 3 f (x + t • h)).le_opNorm (fun _ => h)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
    have hMap : ‖iteratedFDeriv ℝ 3 f (x + t • h) (fun _ => h)‖ ≤ B * ‖h‖ ^ 3 :=
      hd.trans (mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) _))
    rw [norm_mul, Real.norm_eq_abs ((1 - t) ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa only [one_mul] using hMap)
  rw [quadraticTaylor_remainder_identity f hf x h, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs] at hInt
  nlinarith

theorem compact_smooth_quadraticTaylor_remainder (f : ℂ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x h : ℂ,
      |f (x + h) - quadraticTaylorPolynomial f x h| ≤ B * ‖h‖ ^ 3 := by
  obtain ⟨B, hB, hh⟩ := hs.exists_bound_iteratedFDeriv hf 3
  refine ⟨B / 2, by positivity, fun x h => ?_⟩
  exact quadraticTaylor_remainder_bound f (hf.of_le (by simp)) B (hh 3 le_rfl) x h

end EllipticLaw.Section4
