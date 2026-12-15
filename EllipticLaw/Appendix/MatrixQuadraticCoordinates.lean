module

public import EllipticLaw.Appendix.SymmetricQuadraticSmallBall
public import EllipticLaw.Appendix.BilinearPairFunctions

/-! # Appendix A.3: matrix coefficients and Euclidean quadratic operators -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

def matrixQuadratic (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ) (c : ℂ)
    (x : Coordinates d) : ℂ :=
  coordinateBilinearForm H x x + coordinateLinearForm l x + c

def matrixQuadraticEnergy (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ) : ℝ :=
  (∑ i, ∑ j, ‖H i j‖ ^ 2) + coefficientEnergy l

theorem toEuclideanLin_basisFun_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (A.toEuclideanLin ((EuclideanSpace.basisFun (Fin d) ℝ) j)) i = A i j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Matrix.col_apply]

theorem matrix_operator_quadratic_energy (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d → ℝ) :
    operatorQuadraticEnergy A.toEuclideanLin (WithLp.toLp 2 l) =
      matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) := by
  unfold operatorQuadraticEnergy matrixQuadraticEnergy coefficientEnergy
  simp only [EuclideanSpace.real_norm_sq_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    toEuclideanLin_basisFun_apply]
  rw [Finset.sum_comm]
  ring

theorem matrix_operator_quadratic (A : Matrix (Fin d) (Fin d) ℝ) (l : Fin d → ℝ)
    (c : ℝ) (x : Coordinates d) :
    operatorQuadratic A.toEuclideanLin (WithLp.toLp 2 l) c x =
      matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ) x := by
  unfold operatorQuadratic matrixQuadratic coordinateBilinearForm coordinateLinearForm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem matrixQuadraticEnergy_nonneg (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ) :
    0 ≤ matrixQuadraticEnergy H l := by
  unfold matrixQuadraticEnergy coefficientEnergy
  positivity

theorem matrixQuadratic_realPart (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ)
    (c : ℂ) (x : Coordinates d) :
    (matrixQuadratic H l c x).re =
      (matrixQuadratic (fun i j => ((H i j).re : ℂ)) (fun i => ((l i).re : ℂ)) (c.re : ℂ) x).re := by
  simp [matrixQuadratic, coordinateBilinearForm, coordinateLinearForm, Complex.mul_re]

theorem matrixQuadratic_imagPart (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ)
    (c : ℂ) (x : Coordinates d) :
    (matrixQuadratic H l c x).im =
      (matrixQuadratic (fun i j => ((H i j).im : ℂ)) (fun i => ((l i).im : ℂ)) (c.im : ℂ) x).re := by
  simp [matrixQuadratic, coordinateBilinearForm, coordinateLinearForm, Complex.mul_re,
    Complex.mul_im]

theorem matrixQuadraticEnergy_parts (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ) :
    matrixQuadraticEnergy H l =
      matrixQuadraticEnergy (fun i j => ((H i j).re : ℂ)) (fun i => ((l i).re : ℂ)) +
      matrixQuadraticEnergy (fun i j => ((H i j).im : ℂ)) (fun i => ((l i).im : ℂ)) := by
  simp only [matrixQuadraticEnergy, coefficientEnergy, Complex.sq_norm, Complex.normSq_apply,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, Finset.sum_add_distrib]
  ring

theorem matrixQuadratic_smul (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ)
    (c r : ℂ) (x : Coordinates d) :
    matrixQuadratic (fun i j => r * H i j) (fun i => r * l i) (r * c) x =
      r * matrixQuadratic H l c x := by
  simp only [matrixQuadratic, coordinateBilinearForm, coordinateLinearForm, mul_add,
    Finset.mul_sum, mul_assoc]

theorem matrixQuadraticEnergy_smul (H : Matrix (Fin d) (Fin d) ℂ) (l : Fin d → ℂ) (r : ℂ) :
    matrixQuadraticEnergy (fun i j => r * H i j) (fun i => r * l i) =
      ‖r‖ ^ 2 * matrixQuadraticEnergy H l := by
  simp only [matrixQuadraticEnergy, coefficientEnergy, norm_mul, mul_pow, Finset.mul_sum,
    mul_add]

end EllipticLaw
