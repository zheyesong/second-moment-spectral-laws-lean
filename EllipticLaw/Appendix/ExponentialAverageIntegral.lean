module

public import EllipticLaw.Appendix.UnitCircleAverages
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Oscillatory integral bounds for finite unit-circle averages -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem interval_exp_char_integral_norm_le {a : ℝ} (ha : a ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ y in Set.Icc (-R) R, Complex.exp ((a * y : ℝ) * Complex.I)‖ ≤ 2 / |a| := by
  have hc : (a : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero
  have hex : (fun x : ℝ => Complex.exp ((a * x : ℝ) * Complex.I)) =
      (fun x : ℝ => Complex.exp ((a : ℂ) * Complex.I * x)) := by
    funext x
    congr 1
    push_cast
    ring
  rw [hex, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    integral_exp_mul_complex hc]
  push_cast
  calc
    _ ≤ (‖Complex.exp ((a : ℂ) * Complex.I * R)‖ +
        ‖Complex.exp ((a : ℂ) * Complex.I * (-R))‖) / ‖(a : ℂ) * Complex.I‖ := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by
      have h1 : ‖Complex.exp ((a : ℂ) * Complex.I * R)‖ = 1 := by
        have he : (a : ℂ) * Complex.I * R = ((a * R : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp ((a : ℂ) * Complex.I * (-R))‖ = 1 := by
        have he : (a : ℂ) * Complex.I * (-R) = ((a * (-R) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he, Complex.norm_exp_ofReal_mul_I]
      rw [h1, h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num

theorem unitCircleAverage_square_expansion (m Q : ℕ) (z : ℂ) :
    (‖unitCircleAverage m Q z‖ ^ 2 : ℝ) =
      ((m : ℂ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        z ^ (j.val * Q) * conj (z ^ (k.val * Q))).re := by
  have he : ((‖unitCircleAverage m Q z‖ ^ 2 : ℝ) : ℂ) =
      (m : ℂ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        z ^ (j.val * Q) * conj (z ^ (k.val * Q)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [unitCircleAverage, map_mul, map_inv₀, map_natCast, map_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Nat.mul_comm]
    ring
  exact congrArg Complex.re he

theorem unitCircle_exp_power_product (c : ℂ) (t y : ℝ) (j k Q : ℕ) :
    (c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (j * Q) *
      conj ((c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (k * Q)) =
      (c ^ (j * Q) * conj (c ^ (k * Q))) *
        Complex.exp (((((j : ℝ) - k) * Q * t) * y : ℝ) * Complex.I) := by
  simp only [mul_pow, map_mul, map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem exponentialAverage_integral_term_bound {m Q : ℕ} (hQ : 0 < Q)
    (c : ℂ) (hc : ‖c‖ = 1) {t R : ℝ} (ht : t ≠ 0) (hR : 0 ≤ R)
    (j k : Fin m) :
    ‖∫ y in Set.Icc (-R) R,
      (c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (j.val * Q) *
        conj ((c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (k.val * Q))‖ ≤
      (if j = k then 2 * R else 0) + 2 / ((Q : ℝ) * |t|) := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hz : ∀ y : ℝ, ‖c * Complex.exp ((t * y : ℝ) * Complex.I)‖ = 1 := by
    intro y
    rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hj : j = k
  · subst k
    simp only [ite_true]
    have he : ∀ y : ℝ,
        (c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (j.val * Q) *
          conj ((c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (j.val * Q)) = 1 := by
      intro y
      rw [Complex.mul_conj', norm_pow, hz]
      norm_num
    simp_rw [he]
    have hv : (volume : Measure ℝ).real (Set.Icc (-R) R) = 2 * R := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [integral_const]
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      measureReal_restrict_apply_univ, hv, abs_of_nonneg (by linarith : 0 ≤ 2 * R)]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [hj, ite_false, zero_add]
    simp only [unitCircle_exp_power_product, integral_const_mul, norm_mul,
      Complex.norm_conj, norm_pow, hc, one_pow, one_mul]
    have hjk : (j.val : ℝ) - k.val ≠ 0 := by
      intro he
      apply hj
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp he)
    have ha : ((j.val : ℝ) - k.val) * Q * t ≠ 0 :=
      mul_ne_zero (mul_ne_zero hjk hq.ne') ht
    have hd : 1 ≤ |(j.val : ℝ) - k.val| := by
      have hh : (j.val : ℤ) - k.val ≠ 0 := by
        intro h
        apply hjk
        exact_mod_cast h
      have hi := Int.one_le_abs hh
      exact_mod_cast hi
    calc
      _ ≤ 2 / |((j.val : ℝ) - k.val) * Q * t| :=
        interval_exp_char_integral_norm_le ha hR
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num)
          (mul_pos hq (abs_pos.mpr ht))
        rw [abs_mul, abs_mul, abs_of_pos hq]
        nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (Q : ℝ) * |t| by positivity)]

theorem unitCircleAverage_square_expansion_real (m Q : ℕ) (z : ℂ) :
    ‖unitCircleAverage m Q z‖ ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        (z ^ (j.val * Q) * conj (z ^ (k.val * Q))).re := by
  rw [unitCircleAverage_square_expansion]
  have he : (((m : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) = (m : ℂ)⁻¹ ^ 2 := by push_cast; rfl
  rw [← he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    map_sum, Complex.re_sum]

theorem exponentialAverage_integral_square_bound {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (c : ℂ) (hc : ‖c‖ = 1) {t R : ℝ} (ht : t ≠ 0) (hR : 0 ≤ R) :
    (∫ y in Set.Icc (-R) R,
      ‖unitCircleAverage m Q (c * Complex.exp ((t * y : ℝ) * Complex.I))‖ ^ 2) ≤
        2 * R / m + 2 / ((Q : ℝ) * |t|) := by
  let F : Fin m → Fin m → ℝ → ℂ := fun j k y =>
    (c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (j.val * Q) *
      conj ((c * Complex.exp ((t * y : ℝ) * Complex.I)) ^ (k.val * Q))
  have hF : ∀ j k, IntegrableOn (F j k) (Set.Icc (-R) R) := by
    intro j k
    apply Continuous.integrableOn_Icc
    dsimp [F]
    fun_prop
  have he : (∫ y in Set.Icc (-R) R,
      ‖unitCircleAverage m Q (c * Complex.exp ((t * y : ℝ) * Complex.I))‖ ^ 2) =
      (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        (∫ y in Set.Icc (-R) R, F j k y).re := by
    simp_rw [unitCircleAverage_square_expansion_real]
    rw [integral_const_mul, integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro k _
        simpa only [F, RCLike.re_eq_complex_re] using! integral_re (hF j k)
      · intro k _
        exact (hF j k).re
    · intro j _
      exact integrable_finset_sum _ (fun k _ => (hF j k).re)
  rw [he]
  calc
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ k : Fin m,
        ((if j = k then 2 * R else 0) + 2 / ((Q : ℝ) * |t|)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      exact (Complex.re_le_norm _).trans (exponentialAverage_integral_term_bound hQ c hc ht hR j k)
    _ = _ := by
      have hd : (∑ j : Fin m, ∑ k : Fin m, if j = k then 2 * R else 0) = (m : ℝ) * (2 * R) := by
        simp
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hd]
      field_simp
      <;> ring

end EllipticLaw
