module

public import EllipticLaw.Appendix.RegularizedLogDet
public import EllipticLaw.Appendix.RotatedLaws

/-! # Unit rotations of the Gram regularization -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedGram_unit_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : ‖c‖=1) (η : ℝ) :
    regularizedGram (c • A) η=regularizedGram A η := by
  have hcc : star c*c=1 := by
    rw [mul_comm]
    exact unit_norm_mul_conj hc
  have hcc' : c*star c=1 := unit_norm_mul_conj hc
  simp only [regularizedGram,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hcc,hcc',one_smul]

theorem regularizedLogDet_unit_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : ‖c‖=1) (η : ℝ) :
    regularizedLogDet (c • A) η=regularizedLogDet A η := by
  rw [regularizedLogDet,regularizedGram_unit_smul A hc]
  rfl

theorem scalar_sub_unit_smul (A : Matrix ι ι ℂ) (c z : ℂ) :
    Matrix.scalar ι (c*z)-c • A=c • (Matrix.scalar ι z-A) := by
  ext i j
  change (if i=j then c*z else 0)-c*A i j=c*((if i=j then z else 0)-A i j)
  by_cases hij : i=j <;> simp [hij,mul_sub]

theorem regularizedLogDet_rotation (A : Matrix ι ι ℂ) {c : ℂ} (hc : ‖c‖=1) (z : ℂ) (η : ℝ) :
    regularizedLogDet (Matrix.scalar ι (c*z)-c • A) η=
      regularizedLogDet (Matrix.scalar ι z-A) η := by
  rw [scalar_sub_unit_smul,regularizedLogDet_unit_smul _ hc]

end EllipticLaw
