module

public import EllipticLaw.Section5.PositiveScalePressure

/-! # Normalizing the radius bound in the radial realization theorem -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def normalizedRadialLaw (ν : ProbabilityMeasure ℂ) (a : ℝ) : ProbabilityMeasure ℂ :=
  ν.map (fun z => z / (a : ℂ))

theorem normalizedRadialLaw_unit_bound (ν : ProbabilityMeasure ℂ) {a : ℝ} (ha : 0 < a)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ a) :
    ∀ᵐ z ∂(normalizedRadialLaw ν a : Measure ℂ), ‖z‖ ≤ 1 := by
  change ∀ᵐ z ∂Measure.map (fun z : ℂ => z / (a : ℂ)) (ν : Measure ℂ), ‖z‖ ≤ 1
  apply (ae_map_iff (by fun_prop : Measurable (fun z : ℂ => z / (a : ℂ))).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [hBound] with z hz
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact (div_le_one ha).mpr hz

theorem normalizedRadialLaw_squared_cdf (ν : ProbabilityMeasure ℂ) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    squaredRadiusDistribution (normalizedRadialLaw ν a : Measure ℂ) q =
      squaredRadiusDistribution (ν : Measure ℂ) (a ^ 2 * q) := by
  change (Measure.map (fun z : ℂ => z / (a : ℂ)) (ν : Measure ℂ)).real
    {z : ℂ | ‖z‖ ^ 2 ≤ q} = _
  rw [map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext z
  change (‖z / (a : ℂ)‖ ^ 2 ≤ q) ↔ (‖z‖ ^ 2 ≤ a ^ 2 * q)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_pow]
  exact (div_le_iff₀ (pow_pos ha 2)).trans (by rw [mul_comm])

theorem normalizedRadialLaw_ratio (ν : ProbabilityMeasure ℂ) {a : ℝ} (ha : 0 < a)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    AntitoneOn (fun q => squaredRadiusDistribution (normalizedRadialLaw ν a : Measure ℂ) q / q) (Ioi 0) := by
  intro q hq r hr hqr
  change squaredRadiusDistribution (normalizedRadialLaw ν a : Measure ℂ) r / r ≤
    squaredRadiusDistribution (normalizedRadialLaw ν a : Measure ℂ) q / q
  rw [normalizedRadialLaw_squared_cdf ν ha, normalizedRadialLaw_squared_cdf ν ha]
  have h := mul_le_mul_of_nonneg_left
    (hRatio (mul_pos (pow_pos ha 2) hq) (mul_pos (pow_pos ha 2) hr)
      (mul_le_mul_of_nonneg_left hqr (sq_nonneg a))) (sq_nonneg a)
  convert h using 1 <;> field_simp [ha.ne', hq.ne', hr.ne'] <;> ring

end EllipticLaw.Section5
