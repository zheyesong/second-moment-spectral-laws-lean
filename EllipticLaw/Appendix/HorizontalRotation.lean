module

public import EllipticLaw.Appendix.RotatedLaws

/-! # Rotation to horizontal covariance and back to the target ellipse -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def horizontalRotationFactor (τ : ℂ) : ℂ :=
  Complex.exp (((-(τ.arg / 2) : ℝ) : ℂ) * Complex.I)

theorem horizontalRotationFactor_norm (τ : ℂ) : ‖horizontalRotationFactor τ‖ = 1 := by
  norm_num [horizontalRotationFactor, Complex.norm_exp, Complex.mul_re]

theorem horizontalRotationFactor_square_mul (τ : ℂ) :
    horizontalRotationFactor τ ^ 2 * τ = (‖τ‖ : ℂ) := by
  let a : ℂ := (τ.arg : ℂ) * Complex.I
  have hs : horizontalRotationFactor τ ^ 2 = Complex.exp (-a) := by
    rw [horizontalRotationFactor, pow_two, ← Complex.exp_add]
    congr 1
    dsimp only [a]
    push_cast
    ring
  have ht : τ = (‖τ‖ : ℂ) * Complex.exp a := (Complex.norm_mul_exp_arg_mul_I τ).symm
  rw [hs]
  calc
    _ = Complex.exp (-a) * ((‖τ‖ : ℂ) * Complex.exp a) :=
      congrArg (fun w : ℂ => Complex.exp (-a) * w) ht
    _ = (‖τ‖ : ℂ) * (Complex.exp (-a) * Complex.exp a) := by ring
    _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem horizontalRotationFactor_inv (τ : ℂ) :
    (horizontalRotationFactor τ)⁻¹ = Complex.exp (((τ.arg / 2 : ℝ) : ℂ) * Complex.I) := by
  have he : (((-(τ.arg / 2) : ℝ) : ℂ) * Complex.I) =
      -(((τ.arg / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [horizontalRotationFactor, he, Complex.exp_neg, inv_inv]

theorem PairLaw.horizontal_rotation_tau (P : PairLaw) :
    (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)).tau =
      (P.rho : ℂ) := by
  rw [PairLaw.rotate_tau, horizontalRotationFactor_square_mul]
  rfl

theorem ellipticMeasure_eq_map_inverse_horizontalRotation (τ : ℂ) :
    ellipticMeasure τ = Measure.map (fun z => (horizontalRotationFactor τ)⁻¹ * z)
      (horizontalEllipticMeasure ‖τ‖) := by
  rw [horizontalRotationFactor_inv]
  rfl

theorem empiricalEigenvalueMeasure_inverse_rotation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    empiricalEigenvalueMeasure A =
      Measure.map (fun z => c⁻¹ * z) (empiricalEigenvalueMeasure (c • A)) := by
  rw [← empiricalEigenvalueMeasure_smul (c • A) (inv_ne_zero hc), smul_smul,
    inv_mul_cancel₀ hc, one_smul]

end EllipticLaw
