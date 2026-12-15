module
public import EllipticLaw.Section4.FiniteHilbertBlockAlgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Diagonal amplification and continuity of the block representation -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def hilbertDiagonalOperator (Y : H →L[ℂ] H) : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H :=
  hilbertBlockOperator (Matrix.diagonal (fun _ => Y))

theorem hilbertDiagonalOperator_apply (Y : H →L[ℂ] H) (x : FiniteHilbertSum ι H) (i : ι) :
    hilbertDiagonalOperator Y x i = Y (x i) := by
  rw [hilbertDiagonalOperator, hilbertBlockOperator_apply]
  simp [Matrix.diagonal_apply, ite_apply, apply_ite, eq_comm]

theorem hilbertOperatorEntry_diagonal (Y : H →L[ℂ] H) (i j : ι) :
    hilbertOperatorEntry (hilbertDiagonalOperator (ι := ι) Y) i j = if i = j then Y else 0 := by
  rw [hilbertDiagonalOperator, hilbertOperatorEntry_block, Matrix.diagonal_apply]

theorem hilbertDiagonalOperator_star (Y : H →L[ℂ] H) :
    star (hilbertDiagonalOperator (ι := ι) Y) = hilbertDiagonalOperator (star Y) := by
  apply hilbertOperator_ext
  intro i j
  rw [hilbertOperatorEntry_star, hilbertOperatorEntry_diagonal, hilbertOperatorEntry_diagonal]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

theorem hilbertOperatorEntry_mul_diagonal (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H)
    (Y : H →L[ℂ] H) (i j : ι) :
    hilbertOperatorEntry (T * hilbertDiagonalOperator Y) i j = hilbertOperatorEntry T i j * Y := by
  rw [hilbertOperatorEntry_mul]
  simp [hilbertOperatorEntry_diagonal, mul_ite]

theorem hilbertOperatorEntry_diagonal_mul (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H)
    (Y : H →L[ℂ] H) (i j : ι) :
    hilbertOperatorEntry (hilbertDiagonalOperator Y * T) i j = Y * hilbertOperatorEntry T i j := by
  rw [hilbertOperatorEntry_mul]
  simp [hilbertOperatorEntry_diagonal, ite_mul]

variable [Nontrivial H]
local instance : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _

theorem hilbertMatrixRepresentation_continuous :
    Continuous (hilbertMatrixRepresentation (ι := ι) (H := H)) := by
  have hEntry (i j : ι) : Continuous (fun X : CStarMatrix ι ι (H →L[ℂ] H) => X i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (CStarMatrix.ofMatrixL (m := ι) (n := ι) (A := H →L[ℂ] H)).symm.continuous)
  change Continuous (fun X : CStarMatrix ι ι (H →L[ℂ] H) =>
    ∑ i, ∑ j, (hilbertCoordinateEmbedding i).comp ((X i j).comp (hilbertCoordinateProjection j)))
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact continuous_const.clm_comp ((hEntry i j).clm_comp continuous_const)

end EllipticLaw.Section4
