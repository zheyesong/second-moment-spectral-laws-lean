module

public import EllipticLaw.Section4.DiskNoiseMoments
public import EllipticLaw.Section4.QuadraticTaylorRemainder

/-! # Disk averages of planar linear and quadratic Taylor polynomials -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ContDiff

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem complex_real_linear_expansion (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem complex_real_bilinear_diagonal_expansion (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    B z z = B 1 1 * z.re ^ 2 + (B 1 Complex.I + B Complex.I 1) * (z.re * z.im) +
      B Complex.I Complex.I * z.im ^ 2 := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    _ = B (z.re • (1 : ℂ) + z.im • Complex.I)
        (z.re • (1 : ℂ) + z.im • Complex.I) := by rw [← hz]
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring

theorem integral_disk_real_linearMap {R : ℝ} (hR : 0 < R) (L : ℂ →ₗ[ℝ] ℝ) :
    (∫ z : ℂ, L z ∂diskProbabilityMeasure R) = 0 := by
  have hr := continuous_integrable_diskProbabilityMeasure hR (fun z => z.re) (by fun_prop)
  have hi := continuous_integrable_diskProbabilityMeasure hR (fun z => z.im) (by fun_prop)
  calc
    _ = ∫ z : ℂ, (L 1 * z.re + L Complex.I * z.im) ∂diskProbabilityMeasure R :=
      integral_congr_ae (ae_of_all _ (complex_real_linear_expansion L))
    _ = 0 := by
      rw [integral_add (hr.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
        integral_disk_re, integral_disk_im]
      ring

theorem integral_disk_real_bilinear {R : ℝ} (hR : 0 < R) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) :
    (∫ z : ℂ, B z z ∂diskProbabilityMeasure R) = (R ^ 2 / 4) * (B 1 1 + B Complex.I Complex.I) := by
  have hr := continuous_integrable_diskProbabilityMeasure hR (fun z => z.re ^ 2) (by fun_prop)
  have hi := continuous_integrable_diskProbabilityMeasure hR (fun z => z.im ^ 2) (by fun_prop)
  have hc := continuous_integrable_diskProbabilityMeasure hR (fun z => z.re * z.im) (by fun_prop)
  have hSum : Integrable (fun z : ℂ => B 1 1 * z.re ^ 2 +
      (B 1 Complex.I + B Complex.I 1) * (z.re * z.im)) (diskProbabilityMeasure R) :=
    (hr.const_mul (B 1 1)).add (hc.const_mul (B 1 Complex.I + B Complex.I 1))
  have h1 := integral_add hSum (hi.const_mul (B Complex.I Complex.I))
  change (∫ z : ℂ, B 1 1 * z.re ^ 2 + (B 1 Complex.I + B Complex.I 1) * (z.re * z.im) +
      B Complex.I Complex.I * z.im ^ 2 ∂diskProbabilityMeasure R) =
    (∫ z : ℂ, B 1 1 * z.re ^ 2 + (B 1 Complex.I + B Complex.I 1) * (z.re * z.im)
      ∂diskProbabilityMeasure R) + ∫ z : ℂ, B Complex.I Complex.I * z.im ^ 2
      ∂diskProbabilityMeasure R at h1
  have h2 := integral_add (hr.const_mul (B 1 1)) (hc.const_mul (B 1 Complex.I + B Complex.I 1))
  change (∫ z : ℂ, B 1 1 * z.re ^ 2 + (B 1 Complex.I + B Complex.I 1) * (z.re * z.im)
      ∂diskProbabilityMeasure R) = (∫ z : ℂ, B 1 1 * z.re ^ 2 ∂diskProbabilityMeasure R) +
      ∫ z : ℂ, (B 1 Complex.I + B Complex.I 1) * (z.re * z.im) ∂diskProbabilityMeasure R at h2
  calc
    _ = ∫ z : ℂ, (B 1 1 * z.re ^ 2 + (B 1 Complex.I + B Complex.I 1) * (z.re * z.im) +
        B Complex.I Complex.I * z.im ^ 2) ∂diskProbabilityMeasure R :=
      integral_congr_ae (ae_of_all _ (complex_real_bilinear_diagonal_expansion B))
    _ = _ := by
      rw [h1, h2, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_disk_re_sq hR, integral_disk_im_sq hR, integral_disk_re_mul_im]
      ring

theorem integral_disk_quadraticTaylorPolynomial {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (x : ℂ) :
    (∫ h, quadraticTaylorPolynomial f x h ∂diskProbabilityMeasure R) =
      f x + (R ^ 2 / 8) * Laplacian.laplacian f x := by
  letI : IsProbabilityMeasure (diskProbabilityMeasure R) := diskProbabilityMeasure_probability hR
  let B := bilinearIteratedFDerivTwo ℝ f x
  have hEval (h : ℂ) : iteratedFDeriv ℝ 2 f x (fun _ => h) = B h h := by
    rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hLin := continuous_integrable_diskProbabilityMeasure hR (fun h => fderiv ℝ f x h) (by fun_prop)
  have hQuad := continuous_integrable_diskProbabilityMeasure hR
    (fun h => iteratedFDeriv ℝ 2 f x (fun _ => h)) (by fun_prop)
  have hConst : Integrable (fun _ : ℂ => f x) (diskProbabilityMeasure R) := integrable_const _
  have hAdd : Integrable (fun h : ℂ => f x + fderiv ℝ f x h) (diskProbabilityMeasure R) :=
    hConst.add hLin
  have h1 := integral_add hAdd (hQuad.const_mul (1 / 2 : ℝ))
  change (∫ h, f x + fderiv ℝ f x h + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ => h)
      ∂diskProbabilityMeasure R) = (∫ h, f x + fderiv ℝ f x h ∂diskProbabilityMeasure R) +
      ∫ h, (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x (fun _ => h) ∂diskProbabilityMeasure R at h1
  have h2 := integral_add hConst hLin
  change (∫ h, f x + fderiv ℝ f x h ∂diskProbabilityMeasure R) =
    (∫ _h : ℂ, f x ∂diskProbabilityMeasure R) + ∫ h, fderiv ℝ f x h ∂diskProbabilityMeasure R at h2
  simp only [quadraticTaylorPolynomial]
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul]
  have hLinear : (∫ h, fderiv ℝ f x h ∂diskProbabilityMeasure R) = 0 :=
    integral_disk_real_linearMap hR (fderiv ℝ f x).toLinearMap
  rw [hLinear]
  simp_rw [hEval]
  rw [integral_disk_real_bilinear hR B, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have hb1 : B 1 1 = iteratedFDeriv ℝ 2 f x ![1, 1] :=
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv f x 1 1
  have hbI : B Complex.I Complex.I = iteratedFDeriv ℝ 2 f x ![Complex.I, Complex.I] :=
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv f x Complex.I Complex.I
  rw [hb1, hbI]
  ring

end EllipticLaw.Section4
