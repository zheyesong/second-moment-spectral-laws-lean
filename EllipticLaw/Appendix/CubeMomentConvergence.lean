module

public import EllipticLaw.Appendix.CubeSmoothing
public import EllipticLaw.Appendix.MixtureMomentConvergence

/-! # Appendix A.5: the smoothing cube contributes vanishing linear and mixed moments -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory Filter

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem uniformCube_linear_memLp (L : Coordinates d →L[ℝ] ℂ) {R : ℝ} (hR : 0 < R) :
    MemLp L 2 (uniformCube d R) := (uniformCube_memLp d hR).continuousLinearMap_comp L

theorem uniformCube_product_memLp (L K : Coordinates d →L[ℝ] ℂ) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x => L x * K x) 2 (uniformCube d R) := by
  have := uniformCube_probability d hR
  apply MemLp.of_bound (by fun_prop) (‖L‖ * ‖K‖ * (((d : ℝ) + 1) * R) ^ 2)
  filter_upwards [uniformCube_norm_le d hR.le] with x hx
  rw [norm_mul]
  have h := mul_le_mul (L.le_opNorm_of_le hx) (K.le_opNorm_of_le hx) (norm_nonneg _) (by positivity)
  nlinarith

theorem smoothing_cube_linear_contribution_tendsto_zero (L : Coordinates d →L[ℝ] ℂ)
    (R : ℕ → ℝ≥0) (hR : ∀ m, 0 < (R m : ℝ)) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ) * ∫ x, ‖L x‖ ^ 2 ∂uniformCube d (R m))
      atTop (nhds 0) := by
  apply smoothingProbability_absorbs_fourth_moments R _
    (C := (‖L‖ * ((d : ℝ) + 1)) ^ 2) (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  intro m
  have h := uniformCube_linear_square_le L (hR m)
  have hr : (R m : ℝ) ^ 2 ≤ 1 + (R m : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((R m : ℝ) ^ 2 - 1), sq_nonneg (R m : ℝ)]
  have hc : 0 ≤ (‖L‖ * ((d : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hb := mul_le_mul_of_nonneg_left hr hc
  nlinarith

theorem smoothing_cube_product_contribution_tendsto_zero (L K : Coordinates d →L[ℝ] ℂ)
    (R : ℕ → ℝ≥0) (hR : ∀ m, 0 < (R m : ℝ)) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ) *
      ∫ x, ‖L x * K x‖ ^ 2 ∂uniformCube d (R m)) atTop (nhds 0) := by
  apply smoothingProbability_absorbs_fourth_moments R _
    (C := (‖L‖ * ‖K‖ * ((d : ℝ) + 1) ^ 2) ^ 2)
    (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  intro m
  have h := uniformCube_product_square_le L K (hR m)
  have hc : 0 ≤ (‖L‖ * ‖K‖ * ((d : ℝ) + 1) ^ 2) ^ 2 := sq_nonneg _
  nlinarith


theorem cubeSmoothing_linear_square_tendsto (μ : ℕ → Measure (Coordinates d))
    (L : Coordinates d →L[ℝ] ℂ) (R : ℕ → ℝ≥0) (hR : ∀ m, 0 < (R m : ℝ))
    (hf : ∀ᶠ m in atTop, MemLp L 2 (μ m)) {A : ℝ}
    (hA : Tendsto (fun m => ∫ x, ‖L x‖ ^ 2 ∂μ m) atTop (nhds A)) :
    Tendsto (fun m => ∫ x, ‖L x‖ ^ 2 ∂cubeSmoothing (μ m) (R m) (smoothingProbability m (R m)))
      atTop (nhds A) := by
  apply lawMixture_integral_tendsto μ (fun m => uniformCube d (R m))
    (fun m => smoothingProbability m (R m)) (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (R m)))
  · exact hf.mono (fun _ hm => memLp_norm_square_integrable hm)
  · exact Filter.Eventually.of_forall (fun m => memLp_norm_square_integrable (uniformCube_linear_memLp L (hR m)))
  · exact hA
  · exact smoothingProbability_tendsto_zero R
  · exact smoothing_cube_linear_contribution_tendsto_zero L R hR

theorem cubeSmoothing_product_square_tendsto (μ : ℕ → Measure (Coordinates d))
    (L K : Coordinates d →L[ℝ] ℂ) (R : ℕ → ℝ≥0) (hR : ∀ m, 0 < (R m : ℝ))
    (hf : ∀ᶠ m in atTop, MemLp (fun x => L x * K x) 2 (μ m)) {A : ℝ}
    (hA : Tendsto (fun m => ∫ x, ‖L x * K x‖ ^ 2 ∂μ m) atTop (nhds A)) :
    Tendsto (fun m => ∫ x, ‖L x * K x‖ ^ 2 ∂cubeSmoothing (μ m) (R m) (smoothingProbability m (R m)))
      atTop (nhds A) := by
  apply lawMixture_integral_tendsto μ (fun m => uniformCube d (R m))
    (fun m => smoothingProbability m (R m)) (Filter.Eventually.of_forall (fun m => smoothingProbability_le_one m (R m)))
  · exact hf.mono (fun _ hm => memLp_norm_square_integrable hm)
  · exact Filter.Eventually.of_forall (fun m => memLp_norm_square_integrable (uniformCube_product_memLp L K (hR m)))
  · exact hA
  · exact smoothingProbability_tendsto_zero R
  · exact smoothing_cube_product_contribution_tendsto_zero L K R hR

end EllipticLaw
