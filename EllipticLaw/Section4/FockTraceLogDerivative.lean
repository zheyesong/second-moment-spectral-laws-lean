module

public import EllipticLaw.Section4.FockPositiveStates
public import EllipticLaw.Section4.CFCTraceLogDerivative

/-! # The height derivative of the concrete regularized Fock matrix potential -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockRegularizedLogPotential_hasDerivAt (S : Profile ι) (a : ι → ℂ)
    (z : ℂ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun y : ℝ => fockRegularizedLogPotential S a y z)
      (η * (fockNormalizedMatrixTrace (Ring.inverse (fockRegularizedSquaredModulus S a η z))).re) η := by
  let Y : FockProfileMatrixAlgebra ι := fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z
  have h := hasDerivAt_half_state_cfc_log_square_shift
    (φ := (fockPositiveMatrixTrace : FockProfileMatrixAlgebra ι →P[ℂ] ℂ))
    (X := Y * star Y) (mul_star_self_nonneg Y) hη
  change HasDerivAt
    (fun y : ℝ => (fockPositiveMatrixTrace (cfc Real.log (Y * star Y + (y^2) • (1 : FockProfileMatrixAlgebra ι)))).re / 2)
    (η * (fockPositiveMatrixTrace (Ring.inverse (Y * star Y + (η^2) • (1 : FockProfileMatrixAlgebra ι)))).re) η
  simpa only [Algebra.algebraMap_eq_smul_one] using h

end EllipticLaw.Section4
