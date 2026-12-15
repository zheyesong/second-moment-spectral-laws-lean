module

public import EllipticLaw.Section5.ProfileWordCStarEmbedding
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Dimension independent norm bounds for diagonal C-star matrices -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

def cstarDiagonalHom : (ι → A) →⋆ₐ[ℂ] CStarMatrix ι ι A where
  toFun d := CStarMatrix.ofMatrix (Matrix.diagonal d)
  map_zero' := by ext i j; simp [Matrix.diagonal_apply]
  map_one' := by
    ext i j
    change (if i = j then 1 else 0) = (if i = j then 1 else 0)
    rfl
  map_add' d e := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, CStarMatrix.add_apply, hij]
  map_mul' d e := by
    ext i j
    change Matrix.diagonal (fun k => d k * e k) i j =
      (Matrix.diagonal d * Matrix.diagonal e) i j
    exact congrFun (congrFun (Matrix.diagonal_mul_diagonal d e).symm i) j
  commutes' c := by
    ext i j
    simp [CStarMatrix.algebraMap_apply, Matrix.diagonal_apply, Pi.algebraMap_apply]
  map_star' d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [CStarMatrix.star_apply, Matrix.diagonal_apply]
    · simp [CStarMatrix.star_apply, Matrix.diagonal_apply, hij, Ne.symm hij]

theorem cstarDiagonal_norm_le (d : ι → A) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖(CStarMatrix.ofMatrix (Matrix.diagonal d) : CStarMatrix ι ι A)‖ ≤ C := by
  change ‖cstarDiagonalHom d‖ ≤ C
  exact (NonUnitalStarAlgHom.norm_apply_le (cstarDiagonalHom (ι := ι) (A := A)) d).trans
    ((pi_norm_le_iff_of_nonneg hC).mpr hd)

end EllipticLaw.Section5
