module

public import EllipticLaw.Section4.CStarResolventState
public import EllipticLaw.Section4.MatrixEntryState
public import EllipticLaw.Section4.HermitizedFockDyson

/-! # Positive diagonal imaginary parts of the actual Fock Green matrix -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {α : Type*} [DecidableEq α]

theorem fockVacuumState_norm_one :
    ‖(fockVacuumState : (WordFockSpace α →L[ℂ] WordFockSpace α) →L[ℂ] ℂ)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    simpa only [one_mul] using fockVacuumState_norm_bound T
  · have h := (fockVacuumState : (WordFockSpace α →L[ℂ] WordFockSpace α) →L[ℂ] ℂ).le_opNorm 1
    simpa only [fockVacuumState_one, norm_one, mul_one] using h

def fockOperatorPositiveState (α : Type*) [DecidableEq α] :
    (WordFockSpace α →L[ℂ] WordFockSpace α) →P[ℂ] ℂ where
  __ := fockVacuumState
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [fockVacuumState_norm_one, fockVacuumState_one]
    norm_num)

theorem fockOperatorPositiveState_one : fockOperatorPositiveState α 1 = 1 := fockVacuumState_one

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]

theorem fockLinearPencil_green_diag_im_pos (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hD : D.conjTranspose = D) {η : ℝ} (hη : 0 < η) (i : ι) :
    0 < (fockMatrixExpectation (Ring.inverse (fockLinearPencil (D - (Complex.I * η) • 1) B)) i i).im := by
  let φ := matrixEntryPositiveState (fockOperatorPositiveState α) fockOperatorPositiveState_one i
  have hOne : φ 1 = 1 := matrixEntryPositiveState_one _ _ i
  have h := positive_state_resolvent_im_pos φ hOne (fockLinearPencil D B)
    (fockLinearPencil_star D B hD) hη
  rw [← fockLinearPencil_scalar_shift] at h
  exact h

theorem hermitizedFockGreenMatrix_diag_im_pos (S : Profile ι) (d : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (u : HermitizedSite ι) :
    0 < (hermitizedFockGreenMatrix S d η u u).im := by
  exact fockLinearPencil_green_diag_im_pos (hermitizedDiagonalField d)
    (hermitizedCreationCoefficient S) (hermitizedDiagonalField_selfAdjoint d) hη u

end EllipticLaw.Section4
