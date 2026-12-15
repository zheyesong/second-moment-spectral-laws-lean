module

public import EllipticLaw.Appendix.MatrixQuadraticCoordinates
public import EllipticLaw.Appendix.SmallBallDomination

/-! # Appendix A.3: normalized real symmetric matrix quadratics -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem real_matrix_quadratic_powerSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (l : Fin d → ℝ) (c : ℝ)
    (henergy : matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) = 1) :
    HasPowerSmallBall μ (matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ))
      (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (1 / 6) := by
  have he : operatorQuadraticEnergy A.toEuclideanLin (WithLp.toLp 2 l) = 1 :=
    (matrix_operator_quadratic_energy A l).trans henergy
  have hsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hh := symmetric_quadratic_powerSmallBall hd hd4 μ hD hμ A.toEuclideanLin hsym
    (WithLp.toLp 2 l) c he
  have heq : operatorQuadratic A.toEuclideanLin (WithLp.toLp 2 l) c =
      matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ) :=
    funext (matrix_operator_quadratic A l c)
  rw [heq] at hh
  exact hh

theorem real_matrix_quadratic_normalizedSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (l : Fin d → ℝ) (c : ℝ)
    (henergy : 0 < matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ))) :
    HasPowerSmallBall μ (fun x =>
      matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ) x /
        (Real.sqrt (matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ))) : ℂ))
      (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (1 / 6) := by
  let E := matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ))
  let r := (Real.sqrt E)⁻¹
  have hE : 0 < E := henergy
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hE)
  have hrE : r ^ 2 * E = 1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hE.le]
    exact inv_mul_cancel₀ hE.ne'
  have hAs : Matrix.IsSymm (fun i j => r * A i j) :=
    Matrix.IsSymm.ext (fun i j => congrArg (r * ·) (hA.apply i j))
  have hen : matrixQuadraticEnergy (fun i j => ((r * A i j : ℝ) : ℂ))
      (fun i => ((r * l i : ℝ) : ℂ)) = 1 := by
    simp only [Complex.ofReal_mul]
    rw [matrixQuadraticEnergy_smul]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hrE
  have hh := real_matrix_quadratic_powerSmallBall hd hd4 μ hD hμ
    (fun i j => r * A i j) hAs (fun i => r * l i) (r * c) hen
  have he : matrixQuadratic (fun i j => ((r * A i j : ℝ) : ℂ))
      (fun i => ((r * l i : ℝ) : ℂ)) ((r * c : ℝ) : ℂ) =
      (fun x => matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ) x /
        (Real.sqrt E : ℂ)) := by
    funext x
    simp only [Complex.ofReal_mul]
    rw [matrixQuadratic_smul]
    simp only [r, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  rw [he] at hh
  exact hh

end EllipticLaw
