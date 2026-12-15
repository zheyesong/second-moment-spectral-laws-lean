module

public import EllipticLaw.Section4.RowMoments

/-! # Section 4 polynomials with arbitrary unit-modulus permutation coefficients -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure PermutationPhases (ι : Type*) [Fintype ι] where
  coeff : Equiv.Perm ι → ℂ
  unit_modulus : ∀ σ, ‖coeff σ‖ = 1
  identity : coeff 1 = 1

def permanentPhases (ι : Type*) [Fintype ι] : PermutationPhases ι where
  coeff := fun _ => 1
  unit_modulus := fun _ => norm_one
  identity := rfl

def determinantPhases (ι : Type*) [Fintype ι] [DecidableEq ι] : PermutationPhases ι where
  coeff := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  unit_modulus := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  identity := by simp

/-- The row convention `(i, sigma i)` is the convention of Section 4. -/
def phaseSum (w : Equiv.Perm ι → ℂ) (M : Matrix ι ι ℂ) : ℂ :=
  ∑ σ, w σ * ∏ i, M i (σ i)

theorem permanentPhases_sum (M : Matrix ι ι ℂ) :
    phaseSum (permanentPhases ι).coeff M = Matrix.permanent M := by
  simpa only [phaseSum, permanentPhases, one_mul, Matrix.permanent, Matrix.transpose_apply] using!
    Matrix.permanent_transpose M

theorem determinantPhases_sum (M : Matrix ι ι ℂ) :
    phaseSum (determinantPhases ι).coeff M = Matrix.det M := by
  simpa only [phaseSum, determinantPhases, Matrix.det_apply', Matrix.transpose_apply] using!
    Matrix.det_transpose M

def polynomialEntry (a : ι → ℂ) (Y : Matrix ι ι ℂ) (i j : ι) : ℂ[X] :=
  if j = i then Polynomial.X - Polynomial.C (a i + Y i i) else -Polynomial.C (Y i j)

def phasePolynomial (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) : ℂ[X] :=
  ∑ σ, Polynomial.C (w.coeff σ) * ∏ i, polynomialEntry a Y i (σ i)

theorem polynomialEntry_eval (a : ι → ℂ) (Y : Matrix ι ι ℂ) (z : ℂ) (i j : ι) :
    (polynomialEntry a Y i j).eval z = shiftedMatrix a Y z i j := by
  by_cases hij : j = i
  · subst j
    simp [polynomialEntry, shiftedMatrix, Matrix.scalar]
    ring
  · simp [polynomialEntry, shiftedMatrix, Matrix.scalar, hij, Ne.symm hij]

theorem phasePolynomial_eval (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (z : ℂ) :
    (phasePolynomial w a Y).eval z = phaseSum w.coeff (shiftedMatrix a Y z) := by
  simp only [phasePolynomial, phaseSum, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, polynomialEntry_eval]

theorem polynomialEntry_natDegree_le (a : ι → ℂ) (Y : Matrix ι ι ℂ) (i j : ι) :
    (polynomialEntry a Y i j).natDegree ≤ 1 := by
  unfold polynomialEntry
  split_ifs
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp

theorem polynomialEntry_coeff_one (a : ι → ℂ) (Y : Matrix ι ι ℂ) (i j : ι) :
    (polynomialEntry a Y i j).coeff 1 = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [polynomialEntry, h]

theorem permutationPolynomial_coeff_card (a : ι → ℂ) (Y : Matrix ι ι ℂ) (σ : Equiv.Perm ι) :
    (∏ i, polynomialEntry a Y i (σ i)).coeff (Fintype.card ι) = if σ = 1 then 1 else 0 := by
  have hh := Polynomial.coeff_prod_of_natDegree_le Finset.univ
    (fun i => polynomialEntry a Y i (σ i)) 1
    (fun i _ => polynomialEntry_natDegree_le a Y i (σ i))
  simp only [Finset.card_univ, mul_one, polynomialEntry_coeff_one] at hh
  rw [hh]
  by_cases hσ : σ = 1
  · subst σ
    simp
  · rw [if_neg hσ]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem phasePolynomial_natDegree_le (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (phasePolynomial w a Y).natDegree ≤ Fintype.card ι := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C, zero_add]
  calc
    _ ≤ ∑ i, (polynomialEntry a Y i (σ i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ : ι, 1 := Finset.sum_le_sum (fun i _ => polynomialEntry_natDegree_le a Y i (σ i))
    _ = _ := by simp

theorem phasePolynomial_coeff_card (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (phasePolynomial w a Y).coeff (Fintype.card ι) = 1 := by
  simp only [phasePolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    permutationPolynomial_coeff_card]
  simp [w.identity]

theorem phasePolynomial_monic (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (phasePolynomial w a Y).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    (phasePolynomial_natDegree_le w a Y) (phasePolynomial_coeff_card w a Y)

theorem phasePolynomial_natDegree (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (phasePolynomial w a Y).natDegree = Fintype.card ι := by
  apply le_antisymm (phasePolynomial_natDegree_le w a Y)
  exact Polynomial.le_natDegree_of_ne_zero (by rw [phasePolynomial_coeff_card]; exact one_ne_zero)

end EllipticLaw.Section4
