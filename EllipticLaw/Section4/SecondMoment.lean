module

public import EllipticLaw.Section4.PhasePolynomials

/-! # Equation (4.1): the actual second moment equals a shifted permanent

The variance profile need not be symmetric or stochastic. No density or
fourth-moment assumption is used, and the phase coefficients are arbitrary.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activityMatrix (S : Profile ι) (q : ι → ℝ) : Profile ι := S + Matrix.diagonal q

def permutationTerm (S : Profile ι) (a : ι → ℂ) (z : ℂ)
    (σ : Equiv.Perm ι) (x : SampleSpace ι) : ℂ :=
  ∏ i, rowEntry S a z i (σ i) (x i)

def randomPolynomialValue (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (z : ℂ) (x : SampleSpace ι) : ℂ :=
  (phasePolynomial w a (randomMatrix S x)).eval z

theorem randomPolynomialValue_eq_sum (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (z : ℂ) (x : SampleSpace ι) :
    randomPolynomialValue w S a z x = ∑ σ, w.coeff σ * permutationTerm S a z σ x := by
  simp only [randomPolynomialValue, phasePolynomial_eval, phaseSum, shiftedMatrix_apply, permutationTerm]

theorem permutationTerm_gram_integrable (L : CenteredUnitLaw) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) (σ τ : Equiv.Perm ι) :
    Integrable (fun x => permutationTerm S a z σ x * conj (permutationTerm S a z τ x))
      (sampleMeasure L ι) := by
  simpa only [sampleMeasure, permutationTerm] using!
    tensor_gram_integrable (fun _ : ι => rowMeasure L ι)
      (fun i => rowEntry S a z i (σ i)) (fun i => rowEntry S a z i (τ i))
      (fun i => rowEntry_gram_integrable L S a z i (σ i) (τ i))

theorem permutationTerm_gram (L : CenteredUnitLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (σ τ : Equiv.Perm ι) :
    (∫ x, permutationTerm S a z σ x * conj (permutationTerm S a z τ x) ∂sampleMeasure L ι) =
      if σ = τ then ∏ i, ((activityMatrix S (diagonalActivity a z) i (σ i) : ℝ) : ℂ) else 0 := by
  rw [show sampleMeasure L ι = Measure.pi (fun _ : ι => rowMeasure L ι) from rfl]
  rw [show (fun x => permutationTerm S a z σ x * conj (permutationTerm S a z τ x)) =
      (fun x => (∏ i, rowEntry S a z i (σ i) (x i)) * conj (∏ i, rowEntry S a z i (τ i) (x i))) from rfl]
  rw [tensor_gram_integral]
  simp_rw [rowEntry_gram L S hS]
  by_cases hστ : σ = τ
  · subst τ
    simp only [ite_true]
    apply Finset.prod_congr rfl
    intro i _
    simp [activityMatrix, Matrix.diagonal_apply, eq_comm]
  · rw [if_neg hστ]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra h
      push Not at h
      exact hστ (Equiv.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem randomPolynomialValue_square_integrable (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (z : ℂ) :
    Integrable (fun x => ‖randomPolynomialValue w S a z x‖ ^ 2) (sampleMeasure L ι) := by
  simp_rw [randomPolynomialValue_eq_sum]
  exact finite_sum_norm_sq_integrable _ w.coeff (permutationTerm S a z)
    (permutationTerm_gram_integrable L S a z)

theorem secondMoment_eq_permanent (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ) :
    (∫ x, ‖randomPolynomialValue w S a z x‖ ^ 2 ∂sampleMeasure L ι) =
      Matrix.permanent (activityMatrix S (diagonalActivity a z)) := by
  classical
  apply Complex.ofReal_injective
  have hh := finite_sum_second_moment (sampleMeasure L ι) w.coeff (permutationTerm S a z)
    (permutationTerm_gram_integrable L S a z)
  simp_rw [permutationTerm_gram L S hS a z] at hh
  have hw (σ : Equiv.Perm ι) : w.coeff σ * conj (w.coeff σ) = 1 := by
    rw [← norm_sq_as_mul_conj, w.unit_modulus]
    norm_num
  have hinner (σ : Equiv.Perm ι) :
      (∑ τ, (w.coeff σ * conj (w.coeff τ)) *
        (if σ = τ then ∏ i, ((activityMatrix S (diagonalActivity a z) i (σ i) : ℝ) : ℂ) else 0)) =
      ∏ i, ((activityMatrix S (diagonalActivity a z) i (σ i) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single σ]
    · simp [hw]
    · intro τ _ hτ
      simp [Ne.symm hτ]
    · simp
  simp_rw [hinner] at hh
  simp_rw [randomPolynomialValue_eq_sum]
  rw [hh]
  have hp : (∑ σ : Equiv.Perm ι, ∏ i, activityMatrix S (diagonalActivity a z) i (σ i)) =
      Matrix.permanent (activityMatrix S (diagonalActivity a z)) := by
    simpa only [Matrix.permanent, Matrix.transpose_apply] using!
      Matrix.permanent_transpose (activityMatrix S (diagonalActivity a z))
  rw [← hp]
  push_cast
  rfl

def permanentPressure (S : Profile ι) (a : ι → ℂ) (z : ℂ) : ℝ :=
  Real.log (Matrix.permanent (activityMatrix S (diagonalActivity a z))) / (2 * Fintype.card ι)

end EllipticLaw.Section4
