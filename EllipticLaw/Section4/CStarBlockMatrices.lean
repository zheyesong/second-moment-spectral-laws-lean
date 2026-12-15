module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Data.Matrix.Block

/-! # Block operations on C-star matrices -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]

def cstarFromBlocks (P Q R T : CStarMatrix ι ι A) : CStarMatrix (Sum ι ι) (Sum ι ι) A :=
  CStarMatrix.ofMatrix (Matrix.fromBlocks (fun i j => P i j) (fun i j => Q i j)
    (fun i j => R i j) (fun i j => T i j))

theorem cstarFromBlocks_mul (P Q R T P' Q' R' T' : CStarMatrix ι ι A) :
    cstarFromBlocks P Q R T * cstarFromBlocks P' Q' R' T' =
      cstarFromBlocks (P * P' + Q * R') (P * Q' + Q * T') (R * P' + T * R') (R * Q' + T * T') := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;>
    simp only [CStarMatrix.mul_apply, cstarFromBlocks, CStarMatrix.ofMatrix_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, CStarMatrix.add_apply]

theorem cstarFromBlocks_add (P Q R T P' Q' R' T' : CStarMatrix ι ι A) :
    cstarFromBlocks P Q R T + cstarFromBlocks P' Q' R' T' =
      cstarFromBlocks (P + P') (Q + Q') (R + R') (T + T') := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;> rfl

theorem cstarFromBlocks_one : cstarFromBlocks (1 : CStarMatrix ι ι A) 0 0 1 = 1 := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;> simp [cstarFromBlocks, CStarMatrix.one_apply]

theorem cstarFromBlocks_star [StarRing A] (P Q R T : CStarMatrix ι ι A) :
    star (cstarFromBlocks P Q R T) = cstarFromBlocks (star P) (star R) (star Q) (star T) := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;> rfl

theorem cstarFromBlocks_scalar [Algebra ℂ A] (c : ℂ) :
    cstarFromBlocks (algebraMap ℂ (CStarMatrix ι ι A) c) 0 0 (algebraMap ℂ (CStarMatrix ι ι A) c) =
      algebraMap ℂ (CStarMatrix (Sum ι ι) (Sum ι ι) A) c := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;> simp [cstarFromBlocks, CStarMatrix.algebraMap_apply]

end EllipticLaw.Section4
