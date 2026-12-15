module

public import EllipticLaw.Appendix.ComplexMatrixQuadraticSmallBall
public import EllipticLaw.Appendix.PairProductMatrix

/-! # Appendix A.3: the actual centered one-pair quadratic estimate -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.quadraticBlockEnergy (P : PairLaw) (l : Fin P.dim → ℂ) (β : ℂ) : ℝ :=
  coefficientEnergy l + ‖β‖ ^ 2 * P.productMatrixEnergy

theorem PairLaw.matrixQuadraticEnergy_block (P : PairLaw) (l : Fin P.dim → ℂ) (β : ℂ) :
    matrixQuadraticEnergy (fun i j => β * P.productMatrix i j) l = P.quadraticBlockEnergy l β := by
  unfold matrixQuadraticEnergy quadraticBlockEnergy
  rw [P.scaled_productMatrixEnergy]
  ring

theorem PairLaw.matrixQuadratic_block (P : PairLaw) (l : Fin P.dim → ℂ) (β w : ℂ)
    (x : Coordinates P.dim) :
    matrixQuadratic (fun i j => β * P.productMatrix i j) l (-β * P.tau - w) x =
      pairLocalFunction P (l, β) x - w := by
  have hq : coordinateBilinearForm (fun i j => β * P.productMatrix i j) x x =
      β * (P.U x * P.V x) := by
    rw [← P.productMatrix_quadratic x]
    simp only [coordinateBilinearForm, Finset.mul_sum, mul_assoc]
  simp only [matrixQuadratic, hq, pairLocalFunction]
  ring

theorem PairLaw.quadraticBlock_smallBall (P : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Fin P.dim → ℂ) (β w : ℂ),
      P.quadraticBlockEnergy l β = 1 →
      HasPowerSmallBall P.law (fun x => pairLocalFunction P (l, β) x - w) C (1 / 6) := by
  obtain ⟨D, hD⟩ := P.bounded_density
  refine ⟨(max (256 * (D : ℝ) + ∫ x : Coordinates P.dim, ‖x‖ ^ 2 ∂P.law) 1) *
    2 ^ (1 / 6 : ℝ), ?_, ?_⟩
  · exact mul_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ 1)) (Real.rpow_pos_of_pos (by norm_num) _)
  · intro l β w he
    have hsym : Matrix.IsSymm (fun i j => β * P.productMatrix i j) :=
      Matrix.IsSymm.ext (fun i j => congrArg (β * ·) (P.productMatrix_symmetric.apply i j))
    have hh := matrix_quadratic_powerSmallBall P.dim_pos P.dim_le_four P.law hD
      P.memLp_coordinates (fun i j => β * P.productMatrix i j) hsym l (-β * P.tau - w)
      ((P.matrixQuadraticEnergy_block l β).trans he)
    have heq : matrixQuadratic (fun i j => β * P.productMatrix i j) l (-β * P.tau - w) =
        (fun x => pairLocalFunction P (l, β) x - w) := funext (P.matrixQuadratic_block l β w)
    rw [heq] at hh
    exact hh

end EllipticLaw
