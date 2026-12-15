module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-! # Positive normalized diagonal-entry states on C-star matrix algebras -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

def matrixEntryStateLinear (τ : A →L[ℂ] ℂ) (i : ι) : CStarMatrix ι ι A →ₗ[ℂ] ℂ where
  toFun X := τ (X i i)
  map_add' X Y := by change τ (X i i + Y i i) = _; exact map_add τ _ _
  map_smul' c X := by change τ (c • X i i) = _; exact map_smul τ c _

theorem matrixEntryStateLinear_norm_bound (τ : A →L[ℂ] ℂ) (i : ι) (X : CStarMatrix ι ι A) :
    ‖matrixEntryStateLinear τ i X‖ ≤ ‖τ‖ * ‖X‖ := by
  exact (τ.le_opNorm (X i i)).trans
    (mul_le_mul_of_nonneg_left CStarMatrix.norm_entry_le_norm (norm_nonneg τ))

def matrixEntryStateCLM (τ : A →L[ℂ] ℂ) (i : ι) : CStarMatrix ι ι A →L[ℂ] ℂ :=
  (matrixEntryStateLinear τ i).mkContinuous ‖τ‖ (matrixEntryStateLinear_norm_bound τ i)

theorem matrixEntryStateCLM_apply (τ : A →L[ℂ] ℂ) (i : ι) (X : CStarMatrix ι ι A) :
    matrixEntryStateCLM τ i X = τ (X i i) := rfl

theorem matrixEntryStateCLM_one (τ : A →L[ℂ] ℂ) (i : ι) : matrixEntryStateCLM τ i 1 = τ 1 := by
  rw [matrixEntryStateCLM_apply]
  simp [CStarMatrix.one_apply]

theorem normalized_positive_functional_norm (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) :
    ‖φ.toContinuousLinearMap‖ = 1 := by
  have h := φ.ofReal_opNorm_eq_map_one
  rw [hOne] at h
  exact_mod_cast h

theorem matrixEntryStateCLM_norm_one (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) (i : ι) :
    ‖matrixEntryStateCLM φ.toContinuousLinearMap i‖ = 1 := by
  have hOne' : φ.toContinuousLinearMap 1 = 1 := hOne
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    change ‖matrixEntryStateLinear φ.toContinuousLinearMap i X‖ ≤ 1 * ‖X‖
    simpa only [normalized_positive_functional_norm φ hOne, one_mul] using
      matrixEntryStateLinear_norm_bound φ.toContinuousLinearMap i X
  · have h := (matrixEntryStateCLM φ.toContinuousLinearMap i).le_opNorm 1
    simpa only [matrixEntryStateCLM_one, hOne', norm_one, mul_one] using h

def matrixEntryPositiveState (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) (i : ι) : CStarMatrix ι ι A →P[ℂ] ℂ where
  __ := matrixEntryStateCLM φ.toContinuousLinearMap i
  monotone' := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr (by
    rw [matrixEntryStateCLM_norm_one φ hOne i, matrixEntryStateCLM_one]
    change (1 : ℂ) = φ 1
    exact hOne.symm)

theorem matrixEntryPositiveState_apply (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    (i : ι) (X : CStarMatrix ι ι A) : matrixEntryPositiveState φ hOne i X = φ (X i i) := rfl

theorem matrixEntryPositiveState_one (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    (i : ι) : matrixEntryPositiveState φ hOne i 1 = 1 := by
  exact (matrixEntryStateCLM_one φ.toContinuousLinearMap i).trans hOne

end EllipticLaw.Section4
