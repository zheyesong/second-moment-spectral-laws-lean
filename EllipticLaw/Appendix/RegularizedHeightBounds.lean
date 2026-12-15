module

public import EllipticLaw.Appendix.RegularizedHeightTrace

/-! # Uniform finite-matrix normalization at large height -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem regularized_scalar_log_identity {x η : ℝ} (hx : 0 ≤ x) (hη : 0 < η) :
    Real.log (x+η^2)-2*Real.log η = Real.log (1+x/η^2) := by
  have hs : 0 < η^2 := sq_pos_of_pos hη
  have hp : 0 < 1+x/η^2 := by positivity
  have he : x+η^2 = η^2*(1+x/η^2) := by
    field_simp
    <;> ring
  rw [he, Real.log_mul hs.ne' hp.ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  ring

theorem regularized_scalar_log_error {x η : ℝ} (hx : 0 ≤ x) (hη : 0 < η) :
    0 ≤ Real.log (x+η^2)-2*Real.log η ∧
      Real.log (x+η^2)-2*Real.log η ≤ x/η^2 := by
  rw [regularized_scalar_log_identity hx hη]
  have hquot : 0 ≤ x/η^2 := div_nonneg hx (sq_nonneg _)
  refine ⟨Real.log_nonneg (by linarith),?_⟩
  have hh := Real.log_le_sub_one_of_pos (show 0 < 1+x/η^2 by linarith)
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem regularizedLogDet_height_error_eq_sum (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    regularizedLogDet A η-Real.log η =
      (∑ i, (Real.log ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i+η^2)-
        2*Real.log η))/(2*Fintype.card ι) := by
  have hN : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [regularizedLogDet_eq_eigenvalue_sum A hη, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem regularizedLogDet_height_error (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    0 ≤ regularizedLogDet A η-Real.log η ∧
      regularizedLogDet A η-Real.log η ≤ matrixFrobeniusSq A/(2*Fintype.card ι*η^2) := by
  have hN : 0 < (2*Fintype.card ι:ℝ) := by positivity
  rw [regularizedLogDet_height_error_eq_sum A hη]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ =>
    (regularized_scalar_log_error ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) hη).1)) hN.le,?_⟩
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ =>
    (regularized_scalar_log_error ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) hη).2)
  have hh := div_le_div_of_nonneg_right hs hN.le
  rw [← Finset.sum_div, gram_eigenvalues_sum_eq_frobeniusSq] at hh
  convert hh using 1
  ring

end EllipticLaw
