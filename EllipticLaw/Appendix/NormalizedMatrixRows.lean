module

public import EllipticLaw.Appendix.ProjectionNegativeMoments

/-! # Appendix A.3: normalized matrix rows and their Frobenius weights -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coefficientEnergy_eq_zero_iff {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    coefficientEnergy a = 0 ↔ a = 0 := by
  constructor
  · intro hh
    have hn := norm_sq_le_coefficientEnergy a
    rw [hh] at hn
    have hz : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
    exact norm_eq_zero.mp hz
  · intro hh
    simp [hh, coefficientEnergy]

def normalizedLinearCoefficients {d : ℕ} (a : Fin d → ℂ) : Fin d → ℂ :=
  fun i => a i / (Real.sqrt (coefficientEnergy a) : ℂ)

theorem normalizedLinearCoefficients_energy {d : ℕ} (a : Fin d → ℂ)
    (ha : 0 < coefficientEnergy a) : coefficientEnergy (normalizedLinearCoefficients a) = 1 := by
  unfold coefficientEnergy normalizedLinearCoefficients
  simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_div, Real.sq_sqrt (coefficientEnergy_nonneg a)]
  exact div_self ha.ne'

theorem normalizedLinearCoefficients_form {d : ℕ} (a : Fin d → ℂ) (x : Coordinates d) :
    coordinateLinearForm (normalizedLinearCoefficients a) (fun i => x i) =
      coordinateLinearForm a (fun i => x i) / (Real.sqrt (coefficientEnergy a) : ℂ) := by
  simp only [normalizedLinearCoefficients, coordinateLinearForm, div_mul_eq_mul_div,
    Finset.sum_div]

def matrixRowEnergy {ι : Type*} [Fintype ι] {d : ℕ} (A : ι → Fin d → ℂ) : ℝ :=
  ∑ i, coefficientEnergy (A i)

def matrixCoordinateSquareSum {ι : Type*} [Fintype ι] {d : ℕ}
    (A : ι → Fin d → ℂ) (x : Coordinates d) : ℝ :=
  ∑ i, ‖coordinateLinearForm (A i) (fun j => x j)‖ ^ 2

theorem matrixRowEnergy_nonneg {ι : Type*} [Fintype ι] {d : ℕ} (A : ι → Fin d → ℂ) :
    0 ≤ matrixRowEnergy A := Finset.sum_nonneg (fun i _ => coefficientEnergy_nonneg (A i))

theorem matrixCoordinateSquareSum_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (A : ι → Fin d → ℂ) (x : Coordinates d) : 0 ≤ matrixCoordinateSquareSum A x := by
  unfold matrixCoordinateSquareSum
  positivity

theorem normalized_matrix_rows_identity {ι : Type*} [Fintype ι] {d : ℕ}
    (A : ι → Fin d → ℂ) (x : Coordinates d) :
    (∑ i, (coefficientEnergy (A i) / matrixRowEnergy A) *
      ‖coordinateLinearForm (normalizedLinearCoefficients (A i)) (fun j => x j)‖ ^ 2) =
      matrixCoordinateSquareSum A x / matrixRowEnergy A := by
  unfold matrixCoordinateSquareSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : coefficientEnergy (A i) = 0
  · have hzA := (coefficientEnergy_eq_zero_iff (A i)).mp hz
    simp [hzA, coordinateLinearForm, coefficientEnergy, normalizedLinearCoefficients]
  · have hi : 0 < coefficientEnergy (A i) :=
      lt_of_le_of_ne (coefficientEnergy_nonneg (A i)) (Ne.symm hz)
    rw [normalizedLinearCoefficients_form, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hi.le]
    field_simp

end EllipticLaw
