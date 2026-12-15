module

public import EllipticLaw.Appendix.RealMatrixQuadraticSmallBall

/-! # Appendix A.3: one-block complex symmetric quadratic small balls -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matrix_quadratic_smallBall_of_real_projection {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (f : Coordinates d → ℂ) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm)
    (l : Fin d → ℝ) (c : ℝ)
    (henergy : 1 / 2 ≤ matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)))
    (hproj : ∀ x, ‖matrixQuadratic (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ)) (c : ℂ) x‖ ≤ ‖f x‖) :
    HasPowerSmallBall μ f ((max (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) 1) * 2 ^ (1 / 6 : ℝ)) (1 / 6) := by
  let E := matrixQuadraticEnergy (fun i j => (A i j : ℂ)) (fun i => (l i : ℂ))
  have hE : 0 < E := by dsimp [E]; linarith
  have hs := real_matrix_quadratic_normalizedSmallBall hd hd4 μ hD hμ A hA l c hE
  have hs' := hs.mono_constant (le_max_left _ 1)
  apply hs'.of_norm_domination (le_max_right _ 1) (by norm_num) (show (0 : ℝ) < 2 by norm_num)
  intro x
  have hroot : 1 / 2 ≤ Real.sqrt E := by
    have hh := Real.sq_sqrt hE.le
    have hr := Real.sqrt_nonneg E
    change 1 / 2 ≤ E at henergy
    nlinarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg E)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hE)).mpr
  have hh := hproj x
  nlinarith [norm_nonneg (f x)]

theorem matrix_quadratic_powerSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsSymm) (l : Fin d → ℂ) (c : ℂ)
    (henergy : matrixQuadraticEnergy H l = 1) :
    HasPowerSmallBall μ (matrixQuadratic H l c)
      ((max (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) 1) * 2 ^ (1 / 6 : ℝ)) (1 / 6) := by
  have hparts := matrixQuadraticEnergy_parts H l
  rw [henergy] at hparts
  by_cases hre : 1 / 2 ≤ matrixQuadraticEnergy (fun i j => ((H i j).re : ℂ)) (fun i => ((l i).re : ℂ))
  · apply matrix_quadratic_smallBall_of_real_projection hd hd4 μ hD hμ (matrixQuadratic H l c)
      (fun i j => (H i j).re) (hH.map Complex.re) (fun i => (l i).re) c.re hre
    intro x
    have he : matrixQuadratic (fun i j => ((H i j).re : ℂ)) (fun i => ((l i).re : ℂ)) (c.re : ℂ) x =
        ((matrixQuadratic H l c x).re : ℂ) := by
      apply Complex.ext
      · exact (matrixQuadratic_realPart H l c x).symm
      · simp [matrixQuadratic, coordinateBilinearForm, coordinateLinearForm]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  · have him : 1 / 2 ≤ matrixQuadraticEnergy (fun i j => ((H i j).im : ℂ)) (fun i => ((l i).im : ℂ)) := by
      linarith
    apply matrix_quadratic_smallBall_of_real_projection hd hd4 μ hD hμ (matrixQuadratic H l c)
      (fun i j => (H i j).im) (hH.map Complex.im) (fun i => (l i).im) c.im him
    intro x
    have he : matrixQuadratic (fun i j => ((H i j).im : ℂ)) (fun i => ((l i).im : ℂ)) (c.im : ℂ) x =
        ((matrixQuadratic H l c x).im : ℂ) := by
      apply Complex.ext
      · exact (matrixQuadratic_imagPart H l c x).symm
      · simp [matrixQuadratic, coordinateBilinearForm, coordinateLinearForm]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _

end EllipticLaw
