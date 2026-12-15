module

public import EllipticLaw.Appendix.StableCapacityExtraction
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight

/-! # Strictly positive products of linear forms

These polynomials supply the positivity and stability hypotheses needed for
iterated capacity extraction.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def positiveLinearForm {n : ℕ} (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.C (a j) * MvPolynomial.X j

def matrixProductPolynomial {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ := ∏ i, positiveLinearForm (A i)

theorem positiveLinearForm_homogeneous {n : ℕ} (a : Fin n → ℝ) :
    (positiveLinearForm a).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem positiveLinearForm_coeff_nonneg {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (d : Fin n →₀ ℕ) :
    0 ≤ (positiveLinearForm a).coeff d := by
  rw [positiveLinearForm, MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg
  intro j _
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs <;> simp_all

theorem positiveLinearForm_coeff_single {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (positiveLinearForm a).coeff (Finsupp.single j 1) = a j := by
  rw [positiveLinearForm, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, mul_ite, mul_one, mul_zero]
  have he (i : Fin n) : Finsupp.single i (1:ℕ) = Finsupp.single j 1 ↔ i = j := by
    constructor
    · intro h
      by_contra hn
      have hh := congrArg (fun d : Fin n →₀ ℕ => d i) h
      simp [Finsupp.single_eq_of_ne hn] at hh
    · rintro rfl
      rfl
  simp_rw [he]
  simp

theorem PositiveHomogeneous.linear_mul {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : PositiveHomogeneous p d)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    PositiveHomogeneous (positiveLinearForm a * p) (d+1) := by
  refine ⟨by simpa [add_comm] using (positiveLinearForm_homogeneous a).mul hp.homogeneous, ?_⟩
  intro v hv
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hz : v = 0 := Finsupp.ext hn
    simp [hz] at hv
  obtain ⟨i, hi⟩ := hex
  let w := v - Finsupp.single i 1
  have hw : w + Finsupp.single i 1 = v := Finsupp.sub_add_single_one_cancel hi
  have hwd : w.degree = d := by
    have hh := congrArg Finsupp.degree hw
    simp only [map_add, Finsupp.degree_single, hv] at hh
    omega
  have hterm : 0 < (positiveLinearForm a).coeff (Finsupp.single i 1) * p.coeff w := by
    rw [positiveLinearForm_coeff_single]
    exact mul_pos (ha i) (hp.coeff_pos w hwd)
  rw [MvPolynomial.coeff_mul]
  apply hterm.trans_le
  apply Finset.single_le_sum (a := (Finsupp.single i 1, w))
    (f := fun b => (positiveLinearForm a).coeff b.1 * p.coeff b.2)
  · intro b _
    exact mul_nonneg (positiveLinearForm_coeff_nonneg a (fun j => (ha j).le) _)
      (hp.coeff_nonneg _)
  · exact Finset.mem_antidiagonal.mpr (by simpa [add_comm] using hw)

theorem matrixProductPolynomial_positive {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) : PositiveHomogeneous (matrixProductPolynomial A) m := by
  induction m with
  | zero =>
    constructor
    · simpa [matrixProductPolynomial] using (MvPolynomial.isHomogeneous_one (σ := Fin n) (R := ℝ))
    · intro d hd
      have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd
      simp [matrixProductPolynomial, he]
  | succ m ih =>
    have he : matrixProductPolynomial A =
        positiveLinearForm (A 0) * matrixProductPolynomial (fun i : Fin m => A i.succ) := by
      exact Fin.prod_univ_succ _
    rw [he]
    exact (ih _ (fun i j => hA i.succ j)).linear_mul _ (hA 0)

theorem positiveLinearForm_complex_eval {n : ℕ} (a : Fin n → ℝ) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) z (positiveLinearForm a) =
      ∑ j, (a j : ℂ) * z j := by
  simp [positiveLinearForm]

theorem matrixProductPolynomial_stable {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) : StrongUpperStable (matrixProductPolynomial A) := by
  intro z hz hs
  simp only [matrixProductPolynomial, MvPolynomial.eval₂_prod, positiveLinearForm_complex_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hex : ∃ j, 0 < (z j).im := by
    by_contra h
    push_neg at h
    have hh := Finset.sum_nonpos (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => h j)
    exact (not_lt_of_ge hh) hs
  obtain ⟨j, hj⟩ := hex
  have him : 0 < (∑ k, (A i k : ℂ) * z k).im := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact (mul_pos (hA i j) hj).trans_le (Finset.single_le_sum
      (fun k _ => mul_nonneg (hA i k).le (hz k)) (Finset.mem_univ j))
  intro heq
  simp [heq] at him

end EllipticLaw
