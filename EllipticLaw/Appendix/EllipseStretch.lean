module

public import EllipticLaw.Appendix.EllipticOptimization
public import EllipticLaw.Appendix.EllipticMeasureNormalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # The real-linear stretch from the unit disk to the horizontal ellipse -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipseStretch (ρ : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨(1+ρ)*z.re,(1-ρ)*z.im⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' r z := by apply Complex.ext <;> simp [mul_assoc] <;> ring

@[simp] theorem ellipseStretch_re (ρ : ℝ) (z : ℂ) : (ellipseStretch ρ z).re = (1+ρ)*z.re := rfl
@[simp] theorem ellipseStretch_im (ρ : ℝ) (z : ℂ) : (ellipseStretch ρ z).im = (1-ρ)*z.im := rfl

theorem ellipseStretch_eq_complex (ρ : ℝ) (z : ℂ) :
    ellipseStretch ρ z = z+(ρ:ℂ)*starRingEnd ℂ z := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem ellipseStretch_ellipseCoordinate {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    ellipseStretch ρ (ellipseCoordinate ρ z) = z := by
  apply Complex.ext <;> simp only [ellipseStretch_re,ellipseStretch_im,ellipseCoordinate]
  · exact mul_div_cancel₀ _ (by linarith)
  · exact mul_div_cancel₀ _ (by linarith)

theorem ellipseCoordinate_ellipseStretch {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    ellipseCoordinate ρ (ellipseStretch ρ z) = z := by
  apply Complex.ext <;> simp only [ellipseCoordinate,ellipseStretch_re,ellipseStretch_im]
  · exact mul_div_cancel_left₀ _ (by linarith)
  · exact mul_div_cancel_left₀ _ (by linarith)

def ellipseStretchEquiv {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) : ℂ ≃ₗ[ℝ] ℂ where
  toLinearMap := ellipseStretch ρ
  invFun := ellipseCoordinate ρ
  left_inv := ellipseCoordinate_ellipseStretch hρ hρ1
  right_inv := ellipseStretch_ellipseCoordinate hρ hρ1

theorem ellipseStretch_determinant (ρ : ℝ) : LinearMap.det (ellipseStretch ρ) = 1-ρ^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hMat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (ellipseStretch ρ) =
      !![1+ρ,0;0,1-ρ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,ellipseStretch]
  rw [hMat,Matrix.det_fin_two]
  simp
  ring

theorem ellipseStretch_preimage_ellipse {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ellipseStretch ρ ⁻¹' ellipse ρ = Metric.ball (0:ℂ) 1 := by
  have hp : 1+ρ ≠ 0 := by linarith
  have hm : 1-ρ ≠ 0 := by linarith
  ext z
  simp only [Set.mem_preimage,ellipse,Set.mem_setOf_eq,ellipseStretch_re,ellipseStretch_im,
    Metric.mem_ball,dist_zero_right]
  rw [mul_pow,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp),mul_div_cancel_left₀ _ (pow_ne_zero 2 hm)]
  have hn : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  constructor <;> intro hz <;> nlinarith [norm_nonneg z]

theorem ellipseStretch_image_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ellipseStretch ρ '' Metric.ball (0:ℂ) 1 = ellipse ρ := by
  rw [← ellipseStretch_preimage_ellipse hρ hρ1]
  exact Set.image_preimage_eq _ (ellipseStretchEquiv hρ hρ1).surjective

end EllipticLaw
