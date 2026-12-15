module

public import EllipticLaw.Appendix.ComplexMatrixQuadraticSmallBall

/-! # Arbitrary positive coefficient scales for one complex matrix quadratic -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matrix_quadratic_normalizedSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsSymm) (l : Fin d → ℂ) (c : ℂ)
    (henergy : 0 < matrixQuadraticEnergy H l) :
    HasPowerSmallBall μ (fun x => matrixQuadratic H l c x /
      (Real.sqrt (matrixQuadraticEnergy H l) : ℂ))
      ((max (256*(D:ℝ)+(∫ x : Coordinates d, ‖x‖^2 ∂μ)) 1)*2^(1/6:ℝ)) (1/6) := by
  let E := matrixQuadraticEnergy H l
  let r := (Real.sqrt E)⁻¹
  have hE : 0 < E := henergy
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hE)
  have hrE : r^2*E = 1 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hE.le]
    exact inv_mul_cancel₀ hE.ne'
  have hsym : Matrix.IsSymm (fun i j => (r:ℂ)*H i j) :=
    Matrix.IsSymm.ext (fun i j => congrArg ((r:ℂ)*·) (hH.apply i j))
  have he : matrixQuadraticEnergy (fun i j => (r:ℂ)*H i j) (fun i => (r:ℂ)*l i) = 1 := by
    rw [matrixQuadraticEnergy_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact hrE
  have hh := matrix_quadratic_powerSmallBall hd hd4 μ hD hμ
    (fun i j => (r:ℂ)*H i j) hsym (fun i => (r:ℂ)*l i) ((r:ℂ)*c) he
  have hf : matrixQuadratic (fun i j => (r:ℂ)*H i j) (fun i => (r:ℂ)*l i) ((r:ℂ)*c) =
      (fun x => matrixQuadratic H l c x/(Real.sqrt E:ℂ)) := by
    funext x
    rw [matrixQuadratic_smul]
    simp only [r,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  rw [hf] at hh
  exact hh

end EllipticLaw
