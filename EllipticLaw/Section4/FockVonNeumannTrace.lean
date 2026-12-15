module

public import EllipticLaw.Section4.FockTomitaCommutant
public import EllipticLaw.Section4.TraceFromSquareIdentity
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-! # The faithful normalized tracial vacuum state on the concrete von Neumann algebra -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {κ : Type*} [DecidableEq κ]

theorem fockCircularVonNeumannState_tracial
    (S T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra) :
    fockCircularVonNeumannState κ (S * T) = fockCircularVonNeumannState κ (T * S) :=
  tracial_of_star_mul_eq_mul_star (fockCircularVonNeumannState κ).toLinearMap
    fockCircularVonNeumannState_star_mul_eq_mul_star S T

/-- The state is a vector functional continuous for the actual weak operator
topology. This is the concrete normality property, independent of norm continuity. -/
theorem fockVacuumState_wot_continuous :
    Continuous (fun T : CircularFockSpace κ →WOT[ℂ] CircularFockSpace κ =>
      fockVacuumState T.toCLM) := by
  exact (ContinuousLinearMapWOT.continuous_iff.mp continuous_id) fockVacuum fockVacuum

theorem fockCircularVonNeumannState_norm_one : ‖fockCircularVonNeumannState κ‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖fockVacuumState (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)‖ ≤
      1 * ‖(T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)‖
    simpa only [one_mul] using fockVacuumState_norm_bound
      (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
  · have h := (fockCircularVonNeumannState κ).le_opNorm 1
    simpa only [fockCircularVonNeumannState_one, norm_one, mul_one] using h

end EllipticLaw.Section4
