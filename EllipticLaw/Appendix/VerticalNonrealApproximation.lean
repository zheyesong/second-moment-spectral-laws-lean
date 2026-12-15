module

public import EllipticLaw.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Explicit nonreal approximations to real points in the plane -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def verticalApproximation (z : ℂ) (n : ℕ) : ℂ := z+((1/((n:ℝ)+1):ℝ):ℂ)*Complex.I

theorem verticalApproximation_tendsto (z : ℂ) : Tendsto (verticalApproximation z) atTop (nhds z) := by
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds 0) := by
    have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using hh
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  simpa only [verticalApproximation,Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using!
    tendsto_const_nhds.add (hc.mul_const Complex.I)

theorem verticalApproximation_nonreal {z : ℂ} (hz : z.im = 0) (n : ℕ) :
    (verticalApproximation z n).im ≠ 0 := by
  simp only [verticalApproximation,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,hz,zero_mul,add_zero,zero_add,mul_one]
  positivity

theorem samplingFraction_verticalApproximation {z : ℂ} (hz : z.im = 0) (ρ : ℝ) (n : ℕ) :
    samplingFraction ρ z ≤ samplingFraction ρ (verticalApproximation z n) := by
  simp only [samplingFraction,verticalApproximation,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hz,mul_zero,zero_mul,add_zero,
    zero_add,sub_zero,mul_one,zero_pow two_ne_zero,zero_div]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))

end EllipticLaw
