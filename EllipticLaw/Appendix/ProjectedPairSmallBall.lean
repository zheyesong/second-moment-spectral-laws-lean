module

public import EllipticLaw.Appendix.ProjectedPairSecondMoment
public import EllipticLaw.Appendix.NormalizedComplexQuadraticSmallBall

/-! # One-pair real projected polynomial small balls in the correct coefficient norm -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.projectedLocalEnergy (P : PairLaw) (l : Fin P.dim → ℝ) (β : ℂ) : ℝ :=
  realRowEnergy l+P.projectedProductEnergy β

def PairLaw.projectedLocalPolynomial (P : PairLaw) (l : Fin P.dim → ℝ) (β : ℂ)
    (x : Coordinates P.dim) : ℝ := realCoordinateProjection l x+(β*(P.U x*P.V x-P.tau)).re

theorem PairLaw.projectedLocal_matrixEnergy (P : PairLaw) (l : Fin P.dim → ℝ) (β : ℂ) :
    matrixQuadraticEnergy (fun i j => ((β*P.productMatrix i j).re : ℂ)) (fun i => (l i : ℂ)) =
      P.projectedLocalEnergy l β := by
  simp only [matrixQuadraticEnergy,coefficientEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    projectedLocalEnergy,realRowEnergy,projectedProductEnergy]
  ring

theorem PairLaw.projectedLocal_matrix (P : PairLaw) (l : Fin P.dim → ℝ) (β : ℂ)
    (x : Coordinates P.dim) :
    matrixQuadratic (fun i j => ((β*P.productMatrix i j).re : ℂ)) (fun i => (l i : ℂ))
      (-(β*P.tau).re : ℂ) x = (P.projectedLocalPolynomial l β x : ℂ) := by
  simp only [matrixQuadratic,coordinateBilinearForm,coordinateLinearForm,projectedLocalPolynomial,
    realCoordinateProjection,mul_sub,Complex.sub_re,PairLaw.projectedProduct_value,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
  ring

theorem PairLaw.projectedLocal_normalizedSmallBall (P : PairLaw)
    (μ : Measure (Coordinates P.dim)) [IsProbabilityMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates P.dim => x) 2 μ)
    (l : Fin P.dim → ℝ) (β w : ℂ) (hE : 0 < P.projectedLocalEnergy l β) :
    HasPowerSmallBall μ
      (fun x => (P.projectedLocalPolynomial l β x : ℂ)/(Real.sqrt (P.projectedLocalEnergy l β):ℂ)-w)
      ((max (256*(D:ℝ)+(∫ x : Coordinates P.dim, ‖x‖^2 ∂μ)) 1)*2^(1/6:ℝ)) (1/6) := by
  let H : Matrix (Fin P.dim) (Fin P.dim) ℂ := fun i j => ((β*P.productMatrix i j).re : ℂ)
  let B := Real.sqrt (P.projectedLocalEnergy l β)
  have hB : 0 < B := Real.sqrt_pos.mpr hE
  have hH : H.IsSymm := Matrix.IsSymm.ext (fun i j =>
    congrArg (fun z : ℂ => ((β*z).re : ℂ)) (P.productMatrix_symmetric.apply i j))
  have he : matrixQuadraticEnergy H (fun i => (l i : ℂ)) = P.projectedLocalEnergy l β :=
    P.projectedLocal_matrixEnergy l β
  have hs := matrix_quadratic_normalizedSmallBall P.dim_pos P.dim_le_four μ hD hμ H hH
    (fun i => (l i : ℂ)) ((-(β*P.tau).re:ℂ)-(B:ℂ)*w) (by rw [he]; exact hE)
  rw [he] at hs
  have hf : (fun x => matrixQuadratic H (fun i => (l i : ℂ))
      ((-(β*P.tau).re:ℂ)-(B:ℂ)*w) x/(B:ℂ)) =
      (fun x => (P.projectedLocalPolynomial l β x:ℂ)/(B:ℂ)-w) := by
    funext x
    have heval : matrixQuadratic H (fun i => (l i : ℂ))
        ((-(β*P.tau).re:ℂ)-(B:ℂ)*w) x =
        (P.projectedLocalPolynomial l β x:ℂ)-(B:ℂ)*w := by
      calc
        _ = matrixQuadratic H (fun i => (l i : ℂ)) (-(β*P.tau).re:ℂ) x-(B:ℂ)*w := by
          unfold matrixQuadratic
          ring
        _ = _ := by rw [P.projectedLocal_matrix l β x]
    rw [heval]
    field_simp [Complex.ofReal_ne_zero.mpr hB.ne']
  rw [hf] at hs
  exact hs

end EllipticLaw
