module

public import EllipticLaw.Appendix.ActiveSupportFactors

/-!
# Appendix A.1: the local cycle Gram factors

Loops have variance `s`, centered transpositions variance `s^2 gamma`, and
reversing a single pair orientation contributes `s kappa` or its conjugate.
These formulas use only the pair-law moments in the paper.
-/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace EllipticLaw

theorem integral_scaled_gram {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℂ) (a b : ℂ) :
    (∫ x, (a * f x) * conj (b * g x) ∂μ) =
      (a * conj b) * ∫ x, f x * conj (g x) ∂μ := by
  have h : (fun x => (a * f x) * conj (b * g x)) =
      fun x => (a * conj b) * (f x * conj (g x)) := by
    funext x
    simp only [map_mul]
    ring
  rw [h, integral_const_mul]

theorem PairLaw.integral_U_conjU (P : PairLaw) :
    (∫ x, P.U x * conj (P.U x) ∂P.law) = 1 := by
  simp_rw [← norm_sq_as_mul_conj]
  rw [integral_complex_ofReal, P.variance_U]
  rfl

theorem PairLaw.integral_V_conjV (P : PairLaw) :
    (∫ x, P.V x * conj (P.V x) ∂P.law) = 1 := by
  simp_rw [← norm_sq_as_mul_conj]
  rw [integral_complex_ofReal, P.variance_V]
  rfl

theorem PairLaw.integral_V_conjU (P : PairLaw) :
    (∫ x, P.V x * conj (P.U x) ∂P.law) = conj P.kappa := by
  rw [PairLaw.kappa, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul, starRingEnd_self_apply]
  ring

theorem PairLaw.integral_centeredProduct_gram (P : PairLaw) :
    (∫ x, (P.U x * P.V x - P.tau) * conj (P.U x * P.V x - P.tau) ∂P.law) =
      (P.gamma : ℂ) := by
  simp_rw [← norm_sq_as_mul_conj]
  exact integral_complex_ofReal

theorem negative_sqrt_gram {s : ℝ} (hs : 0 ≤ s) :
    (-(Real.sqrt s : ℂ)) * conj (-(Real.sqrt s : ℂ)) = (s : ℂ) := by
  simp only [map_neg, Complex.conj_ofReal, neg_mul_neg]
  exact_mod_cast Real.mul_self_sqrt hs

def centeredPairFactor (P : PairLaw) (s : ℝ) (upper lower : Bool)
    (x : Coordinates P.dim) : ℂ :=
  pairFactor P s upper lower x - ∫ y, pairFactor P s upper lower y ∂P.law

def centeredPairGram (P : PairLaw) (s : ℝ) (upper lower upper' lower' : Bool) : ℂ :=
  ∫ x, centeredPairFactor P s upper lower x *
    conj (centeredPairFactor P s upper' lower' x) ∂P.law

theorem centeredPairGram_upper_upper (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) :
    centeredPairGram P s true false true false = (s : ℂ) := by
  unfold centeredPairGram centeredPairFactor
  simp_rw [centered_pairFactor P hs]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [integral_scaled_gram, negative_sqrt_gram hs, P.integral_U_conjU, mul_one]

theorem centeredPairGram_lower_lower (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) :
    centeredPairGram P s false true false true = (s : ℂ) := by
  unfold centeredPairGram centeredPairFactor
  simp_rw [centered_pairFactor P hs]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [integral_scaled_gram, negative_sqrt_gram hs, P.integral_V_conjV, mul_one]

theorem centeredPairGram_upper_lower (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) :
    centeredPairGram P s true false false true = (s : ℂ) * P.kappa := by
  unfold centeredPairGram centeredPairFactor
  simp_rw [centered_pairFactor P hs]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [integral_scaled_gram, negative_sqrt_gram hs]
  rfl

theorem centeredPairGram_lower_upper (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) :
    centeredPairGram P s false true true false = (s : ℂ) * conj P.kappa := by
  unfold centeredPairGram centeredPairFactor
  simp_rw [centered_pairFactor P hs]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [integral_scaled_gram, negative_sqrt_gram hs, P.integral_V_conjU]

theorem centeredPairGram_transposition (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) :
    centeredPairGram P s true true true true = ((s ^ 2 * P.gamma : ℝ) : ℂ) := by
  unfold centeredPairGram centeredPairFactor
  simp_rw [centered_pairFactor P hs]
  simp only [ite_true]
  rw [integral_scaled_gram, P.integral_centeredProduct_gram]
  simp only [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem DiagonalLaw.centered_diagonal_gram (D : DiagonalLaw) {s : ℝ} (hs : 0 ≤ s)
    (z : ℂ) :
    (∫ x, (diagonalFactor D s z true x - ∫ y, diagonalFactor D s z true y ∂D.law) *
      conj (diagonalFactor D s z true x - ∫ y, diagonalFactor D s z true y ∂D.law) ∂D.law) =
      (s : ℂ) := by
  simp_rw [centered_diagonalFactor]
  simp only [ite_true]
  rw [integral_scaled_gram, negative_sqrt_gram hs]
  have h : (∫ x, D.label x * conj (D.label x) ∂D.law) = 1 := by
    simp_rw [← norm_sq_as_mul_conj]
    rw [integral_complex_ofReal, D.variance]
    rfl
  rw [h, mul_one]

end EllipticLaw
