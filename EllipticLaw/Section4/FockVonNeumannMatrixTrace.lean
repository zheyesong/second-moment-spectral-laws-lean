module

public import EllipticLaw.Section4.FockVonNeumannMatrixModel
public import EllipticLaw.Section4.MatrixTraceFaithfulness
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-! # Positivity and faithfulness of the amplified von Neumann vacuum trace -/

@[expose] public section
noncomputable section
open scoped ComplexOrder
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {κ : Type*} [DecidableEq κ]

theorem fockCircularVonNeumannState_faithful_re
    (T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra)
    (hZero : (fockCircularVonNeumannState κ (star T * T)).re = 0) : T = 0 := by
  apply fockCircularVonNeumann_vacuum_separating κ T
  change (fockVacuumState ((ContinuousLinearMap.adjoint
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)).comp
      (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ))).re = 0 at hZero
  rw [fockVacuumState_adjoint_mul, Complex.ofReal_re] at hZero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hZero)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockVonNeumannNormalizedMatrixTrace_faithful (X : FockVonNeumannProfileMatrixAlgebra ι)
    (hX : fockVonNeumannNormalizedMatrixTrace (star X * X) = 0) : X = 0 :=
  matrixTraceState_faithful (fockCircularVonNeumannState (ι × ι))
    (fockCircularVonNeumannState_star_mul_nonneg (ι × ι)) fockCircularVonNeumannState_faithful_re X hX

theorem fockVonNeumannNormalizedMatrixTrace_norm_one :
    ‖(fockVonNeumannNormalizedMatrixTrace : FockVonNeumannProfileMatrixAlgebra ι →L[ℂ] ℂ)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    change ‖matrixTraceState (fockCircularVonNeumannState (ι × ι)) X‖ ≤ 1 * ‖X‖
    simpa only [fockCircularVonNeumannState_norm_one] using
      matrixTraceState_norm_bound (fockCircularVonNeumannState (ι × ι)) X
  · have h := (fockVonNeumannNormalizedMatrixTrace : FockVonNeumannProfileMatrixAlgebra ι →L[ℂ] ℂ).le_opNorm 1
    simpa only [fockVonNeumannNormalizedMatrixTrace_one, norm_one, mul_one] using h

def fockVonNeumannPositiveMatrixTrace : FockVonNeumannProfileMatrixAlgebra ι →P[ℂ] ℂ where
  __ := fockVonNeumannNormalizedMatrixTrace
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [fockVonNeumannNormalizedMatrixTrace_norm_one, fockVonNeumannNormalizedMatrixTrace_one]
    norm_num)

end EllipticLaw.Section4
