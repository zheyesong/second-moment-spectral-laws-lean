module

public import EllipticLaw.Section4.ThirdMultiplierLimits
public import EllipticLaw.Section4.EntryLaw
public import EllipticLaw.Appendix.CoefficientScaleLogIntegrability

/-! # Independent multiplication cancels all mixed third moments -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def thirdMultiplierAction (ν : Measure ℂ) (m : ℕ) : Measure ℂ :=
  ((thirdMultiplierLaw m).prod ν).map (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)

instance thirdMultiplierAction_probability (ν : Measure ℂ) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (thirdMultiplierAction ν m) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem thirdMultiplier_complex_memLp (m : ℕ) :
    MemLp (fun h : ℝ => (h : ℂ)) 2 (thirdMultiplierLaw m) := by
  apply MemLp.of_bound (by fun_prop) (thirdMultiplierIndex m * thirdMultiplierScale m)
  filter_upwards [thirdMultiplier_norm_bounds m] with h hh
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh.2

theorem thirdMultiplierAction_memLp (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : MemLp (fun z : ℂ => z) 2 ν) (m : ℕ) :
    MemLp (fun z : ℂ => z) 2 (thirdMultiplierAction ν m) := by
  unfold thirdMultiplierAction
  apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
  exact independent_product_memLp_two (thirdMultiplier_complex_memLp m) hν

theorem thirdMultiplierAction_centered (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hcenter : (∫ z : ℂ, z ∂ν) = 0) (m : ℕ) : (∫ z : ℂ, z ∂thirdMultiplierAction ν m) = 0 := by
  calc
    _ = ∫ p : ℝ × ℂ, (p.1 : ℂ) * p.2 ∂((thirdMultiplierLaw m).prod ν) := by
      unfold thirdMultiplierAction
      exact integral_map (f := fun z : ℂ => z) (by fun_prop) (by fun_prop)
    _ = (∫ h : ℝ, (h : ℂ) ∂thirdMultiplierLaw m) * ∫ z : ℂ, z ∂ν := by
      simpa only using! (integral_prod_mul (μ := thirdMultiplierLaw m) (ν := ν) (fun h : ℝ => (h : ℂ)) (fun z : ℂ => z))
    _ = 0 := by rw [hcenter, mul_zero]

theorem thirdMultiplierAction_secondMoment (ν : Measure ℂ) [IsProbabilityMeasure ν] (m : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂thirdMultiplierAction ν m) = ∫ z : ℂ, ‖z‖ ^ 2 ∂ν := by
  calc
    _ = ∫ p : ℝ × ℂ, ‖(p.1 : ℂ) * p.2‖ ^ 2 ∂((thirdMultiplierLaw m).prod ν) := by
      unfold thirdMultiplierAction
      exact integral_map (f := fun z : ℂ => ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
    _ = ∫ p : ℝ × ℂ, p.1 ^ 2 * ‖p.2‖ ^ 2 ∂((thirdMultiplierLaw m).prod ν) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = (∫ h : ℝ, h ^ 2 ∂thirdMultiplierLaw m) * ∫ z : ℂ, ‖z‖ ^ 2 ∂ν := by
      simpa only using! (integral_prod_mul (μ := thirdMultiplierLaw m) (ν := ν) (fun h : ℝ => h ^ 2) (fun z : ℂ => ‖z‖ ^ 2))
    _ = _ := by rw [thirdMultiplier_secondMoment, one_mul]

def thirdCancelledEntryLaw (L : CenteredUnitLaw) (m : ℕ) : CenteredUnitLaw where
  law := thirdMultiplierAction L.law m
  probability := inferInstance
  memLp := thirdMultiplierAction_memLp _ L.memLp m
  centered := thirdMultiplierAction_centered _ L.centered m
  variance := (thirdMultiplierAction_secondMoment L.law m).trans L.variance

theorem bounded_complex_mixedMoment_integrable (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ z ∂ν, ‖z‖ ≤ B) (a b : ℕ) :
    Integrable (fun z : ℂ => z ^ a * conj z ^ b) ν := by
  apply Integrable.of_bound (by fun_prop) ((max B 1) ^ (a + b))
  filter_upwards [hB] with z hz
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
  exact pow_le_pow_left₀ (norm_nonneg z) (hz.trans (le_max_left _ _)) _

theorem thirdMultiplier_complex_thirdMoment (m : ℕ) :
    (∫ h : ℝ, (h : ℂ) ^ 3 ∂thirdMultiplierLaw m) = 0 := by
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, thirdMultiplier_thirdMoment, Complex.ofReal_zero]

theorem thirdMultiplierAction_mixedThird (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {B : ℝ} (hB : ∀ᵐ z ∂ν, ‖z‖ ≤ B) (m a b : ℕ) (hab : a + b = 3) :
    Integrable (fun z : ℂ => z ^ a * conj z ^ b) (thirdMultiplierAction ν m) ∧
      (∫ z : ℂ, z ^ a * conj z ^ b ∂thirdMultiplierAction ν m) = 0 := by
  have he (p : ℝ × ℂ) : ((p.1 : ℂ) * p.2) ^ a * conj ((p.1 : ℂ) * p.2) ^ b =
      (p.1 : ℂ) ^ 3 * (p.2 ^ a * conj p.2 ^ b) := by
    rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
    calc
      _ = ((p.1 : ℂ) ^ a * (p.1 : ℂ) ^ b) * (p.2 ^ a * conj p.2 ^ b) := by ring
      _ = _ := by rw [← pow_add, hab]
  have hH := integrable_bernoulliMeasure (thirdMultiplierScale m) (-thirdMultiplierIndex m * thirdMultiplierScale m)
    (thirdMultiplierParameter m) (fun h : ℝ => (h : ℂ) ^ 3)
  have hV := bounded_complex_mixedMoment_integrable ν hB a b
  have hprod := hH.mul_prod hV
  have hi : Integrable (fun z : ℂ => z ^ a * conj z ^ b) (thirdMultiplierAction ν m) := by
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    apply hprod.congr
    filter_upwards [] with p
    exact (he p).symm
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ p : ℝ × ℂ, ((p.1 : ℂ) * p.2) ^ a * conj ((p.1 : ℂ) * p.2) ^ b ∂((thirdMultiplierLaw m).prod ν) := by
      unfold thirdMultiplierAction
      exact integral_map (f := fun z : ℂ => z ^ a * conj z ^ b) (by fun_prop) (by fun_prop)
    _ = ∫ p : ℝ × ℂ, (p.1 : ℂ) ^ 3 * (p.2 ^ a * conj p.2 ^ b) ∂((thirdMultiplierLaw m).prod ν) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall he
    _ = (∫ h : ℝ, (h : ℂ) ^ 3 ∂thirdMultiplierLaw m) * ∫ z : ℂ, z ^ a * conj z ^ b ∂ν := by
      simpa only using! (integral_prod_mul (μ := thirdMultiplierLaw m) (ν := ν) (fun h : ℝ => (h : ℂ) ^ 3) (fun z : ℂ => z ^ a * conj z ^ b))
    _ = 0 := by rw [thirdMultiplier_complex_thirdMoment, zero_mul]

end EllipticLaw.Section4
