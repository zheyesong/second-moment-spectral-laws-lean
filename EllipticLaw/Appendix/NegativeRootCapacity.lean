module

public import EllipticLaw.Appendix.StableRealSpecialization
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A coarse one-variable capacity estimate

For a real polynomial with strictly negative roots, replacing a capacity lower
bound by its linear coefficient loses at most a factor `exp 1`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem multiset_prod_one_add_le_exp_sum (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    (s.map (fun x => 1+x)).prod ≤ Real.exp s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.exp_add]
    apply mul_le_mul
    · linarith [Real.add_one_le_exp a]
    · exact ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    · exact Multiset.prod_nonneg (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        linarith [hs x (Multiset.mem_cons_of_mem hx)])
    · exact (Real.exp_pos _).le

theorem polynomial_negative_roots_factor (P : Polynomial ℝ) (hP : P.Splits)
    (hroots : ∀ r ∈ P.roots, r < 0) (t : ℝ) :
    P.eval t = P.eval 0 * (P.roots.map (fun r => 1+t/(-r))).prod := by
  have hfactor : (P.roots.map (fun r => t-r)).prod =
      (P.roots.map (fun r => -r)).prod *
        (P.roots.map (fun r => 1+t/(-r))).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    have hr0 : r ≠ 0 := (hroots r hr).ne
    field_simp
    <;> ring
  rw [hP.eval_eq_prod_roots t, hP.eval_eq_prod_roots 0, hfactor]
  simp only [zero_sub]
  ring

theorem polynomial_negative_roots_eval_le_exp (P : Polynomial ℝ) (hP : P.Splits)
    (hroots : ∀ r ∈ P.roots, r < 0) (hzero : 0 < P.eval 0)
    (t : ℝ) (ht : 0 ≤ t) :
    P.eval t ≤ P.eval 0 * Real.exp (t * (P.derivative.eval 0 / P.eval 0)) := by
  have hd := hP.eval_derivative_div_eval_of_ne_zero hzero.ne'
  simp only [zero_sub, one_div] at hd
  rw [polynomial_negative_roots_factor P hP hroots t]
  apply mul_le_mul_of_nonneg_left _ hzero.le
  have hb := multiset_prod_one_add_le_exp_sum
    (P.roots.map (fun r => t/(-r))) (by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact div_nonneg ht (neg_nonneg.mpr (hroots r hr).le))
  simp only [Multiset.map_map, Function.comp_def] at hb
  convert hb using 1
  rw [hd, ← Multiset.sum_map_mul_left]
  congr 1

theorem polynomial_negative_roots_capacity (P : Polynomial ℝ) (hP : P.Splits)
    (hroots : ∀ r ∈ P.roots, r < 0) (hzero : 0 < P.eval 0)
    (hder : 0 < P.derivative.eval 0) (C : ℝ)
    (hcap : ∀ t : ℝ, 0 < t → C*t ≤ P.eval t) :
    C * Real.exp (-1) ≤ P.derivative.eval 0 := by
  let d := P.derivative.eval 0 / P.eval 0
  have hd : 0 < d := div_pos hder hzero
  have hlow := hcap d⁻¹ (inv_pos.mpr hd)
  have hupp := polynomial_negative_roots_eval_le_exp P hP hroots hzero d⁻¹
    (inv_nonneg.mpr hd.le)
  change P.eval d⁻¹ ≤ P.eval 0 * Real.exp (d⁻¹*d) at hupp
  rw [inv_mul_cancel₀ hd.ne'] at hupp
  have hCd : C ≤ P.eval 0 * Real.exp 1 * d := by
    have hh := mul_le_mul_of_nonneg_right (hlow.trans hupp) hd.le
    simpa only [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one] using hh
  have heq : P.eval 0 * Real.exp 1 * d = P.derivative.eval 0 * Real.exp 1 := by
    dsimp only [d]
    field_simp
  rw [heq] at hCd
  have hh := mul_le_mul_of_nonneg_right hCd (Real.exp_pos (-1)).le
  simpa only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using hh

end EllipticLaw
