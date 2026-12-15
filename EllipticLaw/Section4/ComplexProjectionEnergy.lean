module

public import EllipticLaw.Section4.TruncatedComplexEnergy

/-! # Selecting a real projection with uniformly positive truncated energy -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def complexProjection (c : Bool) (z : ℂ) : ℝ := if c then z.im else z.re

theorem complexProjection_measurable (c : Bool) : Measurable (complexProjection c) := by
  cases c
  · change Measurable Complex.re
    fun_prop
  · change Measurable Complex.im
    fun_prop

theorem complexProjection_sub (c : Bool) (z w : ℂ) :
    complexProjection c (z - w) = complexProjection c z - complexProjection c w := by
  cases c <;> simp [complexProjection]

theorem complexProjection_sum {ι : Type*} [Fintype ι] (c : Bool) (z : ι → ℂ) :
    complexProjection c (∑ i, z i) = ∑ i, complexProjection c (z i) := by
  cases c <;> simp [complexProjection, Complex.re_sum, Complex.im_sum]

theorem complexProjection_abs_le (c : Bool) (z : ℂ) : |complexProjection c z| ≤ ‖z‖ := by
  cases c
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem complexProjection_difference_bound (c : Bool) (b : ℂ) (p : ℂ × ℂ)
    (hp : p ∈ complexDifferenceWindow) :
    |complexProjection c (b * p.1) - complexProjection c (b * p.2)| ≤ 4 * ‖b‖ := by
  rw [← complexProjection_sub, ← mul_sub]
  calc
    _ ≤ ‖b * (p.1 - p.2)‖ := complexProjection_abs_le c _
    _ = ‖b‖ * ‖p.1 - p.2‖ := norm_mul _ _
    _ ≤ ‖b‖ * 4 := mul_le_mul_of_nonneg_left hp (norm_nonneg b)
    _ = 4 * ‖b‖ := mul_comm _ _

theorem complexProjection_energy_integrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : Bool) (b : ℂ) :
    IntegrableOn (fun p : ℂ × ℂ =>
      (complexProjection c (b * p.1) - complexProjection c (b * p.2)) ^ 2)
      complexDifferenceWindow (μ.prod μ) :=
  truncatedDifferenceEnergy_integrable μ (fun z => complexProjection c (b * z))
    ((complexProjection_measurable c).comp (by fun_prop)) _ complexDifferenceWindow_measurable
    (by positivity) (complexProjection_difference_bound c b)

theorem complexProjection_energy_pair (μ : Measure ℂ) [IsProbabilityMeasure μ] (b : ℂ) :
    truncatedDifferenceEnergy μ (fun z => complexProjection false (b * z)) complexDifferenceWindow +
      truncatedDifferenceEnergy μ (fun z => complexProjection true (b * z)) complexDifferenceWindow =
      ‖b‖ ^ 2 * truncatedComplexDifferenceEnergy μ := by
  unfold truncatedDifferenceEnergy truncatedComplexDifferenceEnergy
  rw [← integral_add (complexProjection_energy_integrable μ false b)
    (complexProjection_energy_integrable μ true b), ← integral_const_mul]
  apply setIntegral_congr_fun complexDifferenceWindow_measurable
  intro p _
  simp only [← complexProjection_sub, ← mul_sub]
  change (b * (p.1 - p.2)).re ^ 2 + (b * (p.1 - p.2)).im ^ 2 = _
  calc
    _ = ‖b * (p.1 - p.2)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    _ = _ := by rw [norm_mul, mul_pow]

theorem complexProjection_energy_sum {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    (∑ j, truncatedDifferenceEnergy μ (fun z => complexProjection false (b j * z)) complexDifferenceWindow) +
      (∑ j, truncatedDifferenceEnergy μ (fun z => complexProjection true (b j * z)) complexDifferenceWindow) =
      truncatedComplexDifferenceEnergy μ := by
  rw [← Finset.sum_add_distrib]
  simp_rw [complexProjection_energy_pair]
  rw [← Finset.sum_mul, hb, one_mul]

theorem exists_complexProjection_energy_lower {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) :
    ∃ c : Bool, r₀ ^ 2 / 8 ≤
      ∑ j, truncatedDifferenceEnergy L.law (fun z => complexProjection c (b j * z)) complexDifferenceWindow := by
  have he := complexProjection_energy_sum L.law b hb
  have hv := L.truncatedComplexDifferenceEnergy_lower hr₀ hQ
  by_cases h : r₀ ^ 2 / 8 ≤
      ∑ j, truncatedDifferenceEnergy L.law (fun z => complexProjection false (b j * z)) complexDifferenceWindow
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    linarith

end EllipticLaw.Section4
