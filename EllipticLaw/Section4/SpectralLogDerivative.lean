module

public import EllipticLaw.Section4.CFCLogRegularization
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Differentiating the regularized logarithm against a fixed compact spectral measure -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem spectral_log_square_shift_integrable (μ : Measure K) [IsFiniteMeasure μ]
    (f : K → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => Real.log (f x + η^2)) μ := by
  have hCont : Continuous (fun x => Real.log (f x + η^2)) :=
    (hf.add continuous_const).log (fun x => (add_pos_of_nonneg_of_pos (hf0 x) (sq_pos_of_pos hη)).ne')
  exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem spectral_log_square_shift_derivative_bound (t : ℝ) (ht : 0 ≤ t)
    {η x : ℝ} (hη : 0 < η) (hx : η / 2 < x) :
    ‖2 * x / (t + x^2)‖ ≤ 4 / η := by
  have hx0 : 0 < x := by linarith
  have hden : 0 < t + x^2 := add_pos_of_nonneg_of_pos ht (sq_pos_of_pos hx0)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 / x := (div_le_div_iff₀ hden hx0).mpr (by nlinarith)
    _ ≤ 4 / η := (div_le_div_iff₀ hx0 hη).mpr (by nlinarith)

theorem hasDerivAt_integral_log_square_shift (μ : Measure K) [IsFiniteMeasure μ]
    (f : K → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun y : ℝ => ∫ x, Real.log (f x + y^2) ∂μ)
      (2 * η * ∫ x, 1 / (f x + η^2) ∂μ) η := by
  have hMeas (y : ℝ) : AEStronglyMeasurable (fun x => Real.log (f x + y^2)) μ :=
    ((hf.measurable.add measurable_const).log).aestronglyMeasurable
  have hDerivMeas : AEStronglyMeasurable (fun x => 2 * η / (f x + η^2)) μ :=
    ((measurable_const.div (hf.measurable.add measurable_const))).aestronglyMeasurable
  have hDiff (a : K) (x : ℝ) (hx : x ∈ Set.Ioi (η / 2)) :
      HasDerivAt (fun y : ℝ => Real.log (f a + y^2)) (2*x/(f a+x^2)) x := by
    have hx0 : 0 < x := by change η/2 < x at hx; linarith
    have hDen : f a + x^2 ≠ 0 := (add_pos_of_nonneg_of_pos (hf0 a) (sq_pos_of_pos hx0)).ne'
    have hBase : HasDerivAt (fun y : ℝ => f a + y^2) (2*x) x := by
      convert ((hasDerivAt_id x).pow 2).const_add (f a) using 1 <;> simp [Pi.pow_apply] <;> ring
    exact hBase.log hDen
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun y x => Real.log (f x + y^2))
    (F' := fun y x => 2*y/(f x+y^2)) (bound := fun _ => 4/η)
    (s := Set.Ioi (η/2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall hMeas) (spectral_log_square_shift_integrable μ f hf hf0 hη) hDerivMeas
    (Eventually.of_forall (fun a x hx => spectral_log_square_shift_derivative_bound (f a) (hf0 a) hη hx))
    (integrable_const _) (Eventually.of_forall hDiff)
  simpa only [div_eq_mul_inv, one_mul, integral_const_mul] using h.2

end EllipticLaw.Section4
