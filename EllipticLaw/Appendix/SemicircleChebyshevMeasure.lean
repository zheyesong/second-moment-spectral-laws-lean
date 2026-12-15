module

public import EllipticLaw.Appendix.SemicircleDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-! # The unit semicircle law as a polynomial weight of the Chebyshev measure -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def semicircleChebyshevWeight (x : ℝ) : ℝ := (2 / Real.pi) * (1 - x ^ 2)

@[fun_prop] theorem semicircleChebyshevWeight_measurable : Measurable semicircleChebyshevWeight := by
  unfold semicircleChebyshevWeight
  fun_prop

theorem unitSemicircle_density_from_Chebyshev {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.sqrt (1 - x ^ 2))⁻¹ * semicircleChebyshevWeight x = unitSemicircleDensity x := by
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  by_cases hz : Real.sqrt (1 - x ^ 2) = 0
  · have he : 1 - x ^ 2 = 0 := (Real.sqrt_eq_zero hx2).mp hz
    simp [semicircleChebyshevWeight, unitSemicircleDensity, he]
  · have he := Real.sq_sqrt hx2
    unfold semicircleChebyshevWeight unitSemicircleDensity
    field_simp
    nlinarith

theorem unitSemicircleDensity_nonneg (x : ℝ) : 0 ≤ unitSemicircleDensity x := by
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem unitSemicircleDensity_zero_outside_Ioc {x : ℝ} (hx : x ∉ Set.Ioc (-1 : ℝ) 1) :
    unitSemicircleDensity x = 0 := by
  have hsq : 1 - x ^ 2 ≤ 0 := by
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx <;> nlinarith
  simp [unitSemicircleDensity, Real.sqrt_eq_zero_of_nonpos hsq]

theorem unitSemicircleMeasure_restrict_density :
    unitSemicircleMeasure = (volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (unitSemicircleDensity x)) := by
  rw [unitSemicircleMeasure_density, ← withDensity_indicator measurableSet_Ioc]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    dsimp only
    rw [unitSemicircleDensity_zero_outside_Ioc hx, ENNReal.ofReal_zero]

theorem integral_unitSemicircle_eq_Chebyshev_weight (f : ℝ → ℝ) :
    (∫ x, f x ∂unitSemicircleMeasure) =
      ∫ x, semicircleChebyshevWeight x * f x ∂Polynomial.Chebyshev.measureT := by
  rw [unitSemicircleMeasure_restrict_density,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    Polynomial.Chebyshev.integral_measureT,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal (unitSemicircleDensity_nonneg _), smul_eq_mul]
  have he := unitSemicircle_density_from_Chebyshev (show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  calc
    _ = ((Real.sqrt (1 - x ^ 2))⁻¹ * semicircleChebyshevWeight x) * f x := by rw [he]
    _ = _ := by rw [Real.sqrt_inv]; ring

end EllipticLaw
