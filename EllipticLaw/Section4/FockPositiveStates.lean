module

public import EllipticLaw.Section4.FockRegularization
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-! # Positive normalized states for the concrete circular matrix model -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

theorem fockCircularCStarState_norm_one : ‖fockCircularCStarState κ‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    simpa only [one_mul] using fockCircularCStarState_norm_bound T
  · have h := (fockCircularCStarState κ).le_opNorm (1 : fockCircularCStarAlgebra κ)
    simpa only [fockCircularCStarState_one, norm_one, mul_one] using h

def fockCircularPositiveState (κ : Type*) [DecidableEq κ] : fockCircularCStarAlgebra κ →P[ℂ] ℂ where
  __ := fockCircularCStarState κ
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [fockCircularCStarState_norm_one, fockCircularCStarState_one]
    norm_num)

theorem fockCircularPositiveState_one : fockCircularPositiveState κ 1 = 1 := fockCircularCStarState_one

theorem fockCircularPositiveState_faithful (T : fockCircularCStarAlgebra κ)
    (h : fockCircularPositiveState κ (star T * T) = 0) : T = 0 :=
  fockCircularCStarState_faithful T h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockNormalizedMatrixTrace_norm_one :
    ‖(fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    simpa only [fockNormalizedMatrixTrace, fockCircularCStarState_norm_one, one_mul] using
      matrixTraceState_norm_bound (fockCircularCStarState (ι × ι)) X
  · have h := (fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ).le_opNorm 1
    simpa only [fockNormalizedMatrixTrace_one, norm_one, mul_one] using h

def fockPositiveMatrixTrace : FockProfileMatrixAlgebra ι →P[ℂ] ℂ where
  __ := fockNormalizedMatrixTrace
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [fockNormalizedMatrixTrace_norm_one, fockNormalizedMatrixTrace_one]
    norm_num)

theorem fockPositiveMatrixTrace_one :
    fockPositiveMatrixTrace (1 : FockProfileMatrixAlgebra ι) = 1 := fockNormalizedMatrixTrace_one

theorem fockNormalizedMatrixTrace_star (X : FockProfileMatrixAlgebra ι) :
    fockNormalizedMatrixTrace (star X) = star (fockNormalizedMatrixTrace X) := by
  apply matrixTraceState_star
  intro T
  change fockVacuumState (star (T : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι))) =
    star (fockVacuumState (T : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)))
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact fockVacuumState_adjoint _

theorem fockNormalizedMatrixTrace_selfAdjoint_im_zero (X : FockProfileMatrixAlgebra ι)
    (hX : IsSelfAdjoint X) : (fockNormalizedMatrixTrace X).im = 0 := by
  have h := fockNormalizedMatrixTrace_star X
  rw [hX.star_eq] at h
  have hh := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hh
  linarith

theorem fockRegularizedLogTrace_im_zero (S : ι → ι → ℝ) (a : ι → ℂ) (η : ℝ) (z : ℂ) :
    (fockNormalizedMatrixTrace (cfc Real.log (fockRegularizedSquaredModulus S a η z))).im = 0 :=
  fockNormalizedMatrixTrace_selfAdjoint_im_zero _ (cfc_predicate _ _)

end EllipticLaw.Section4
