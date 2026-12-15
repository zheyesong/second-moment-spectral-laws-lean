module

public import EllipticLaw.Section5.RadialQuantile
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # uniform quantiles reproduce the actual squared-radius law. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped unitInterval
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def unitRadialQuantile (ν : ProbabilityMeasure ℂ) (p : I) : ℝ :=
  radialQuantile (squaredRadiusDistribution (ν : Measure ℂ)) p

def quantileRadiusLaw (ν : ProbabilityMeasure ℂ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure I) (unitRadialQuantile ν)

def squaredRadiusLaw (ν : ProbabilityMeasure ℂ) : ProbabilityMeasure ℝ :=
  ν.map (fun z : ℂ => ‖z‖ ^ 2)

theorem unitRadialQuantile_measurable (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    Measurable (unitRadialQuantile ν) := by
  have hF := admissible_squared_cdf_continuousOn ν hRatio
  have hF1 := squared_cdf_one_of_unit_bound ν hBound
  have hm : Monotone (unitRadialQuantile ν) := by
    intro p q hpq
    exact radialQuantile_monotone hF hF1 p.property q.property hpq
  exact hm.measurable

theorem squaredRadiusLaw_real_Iic (ν : ProbabilityMeasure ℂ) (q : ℝ) :
    (squaredRadiusLaw ν : Measure ℝ).real (Iic q) = squaredRadiusDistribution (ν : Measure ℂ) q := by
  change (Measure.map (fun z : ℂ => ‖z‖ ^ 2) (ν : Measure ℂ)).real (Iic q) = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

theorem quantileRadiusLaw_real_Iic_unit (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (quantileRadiusLaw ν : Measure ℝ).real (Iic q) = squaredRadiusDistribution (ν : Measure ℂ) q := by
  let F := squaredRadiusDistribution (ν : Measure ℂ)
  have hF := admissible_squared_cdf_continuousOn ν hRatio
  have hF1 := squared_cdf_one_of_unit_bound ν hBound
  let x : I := ⟨F q, ⟨measureReal_nonneg, squaredRadiusDistribution_le_one ν q⟩⟩
  have hPre : (unitRadialQuantile ν) ⁻¹' Iic q = Iic x := by
    ext p
    exact radialQuantile_le_iff hF hF1 (squaredRadiusDistribution_monotone _ ) p.property.2 hq
  change (Measure.map (unitRadialQuantile ν) (volume : Measure I)).real (Iic q) = _
  rw [map_measureReal_apply (unitRadialQuantile_measurable ν hBound hRatio) measurableSet_Iic,
    hPre, Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal x.property.1]

theorem unitRadialQuantile_mem (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) (p : I) :
    unitRadialQuantile ν p ∈ Icc (0 : ℝ) 1 :=
  (radialQuantile_mem (admissible_squared_cdf_continuousOn ν hRatio)
    (squared_cdf_one_of_unit_bound ν hBound) p.property.2).1

theorem probability_real_Iic_of_unit_bound (μ : ProbabilityMeasure ℝ)
    (hBound : ∀ᵐ r ∂(μ : Measure ℝ), r ∈ Icc (0 : ℝ) 1) {q : ℝ} :
    (q < 0 → (μ : Measure ℝ).real (Iic q) = 0) ∧
    (1 ≤ q → (μ : Measure ℝ).real (Iic q) = 1) := by
  constructor
  · intro hq
    have ha : (Iic q : Set ℝ) =ᵐ[(μ : Measure ℝ)] ∅ := by
      filter_upwards [hBound] with r hr
      change (r ≤ q) = False
      exact propext (iff_false_intro (not_le.mpr (hq.trans_le hr.1)))
    rw [measureReal_congr ha, measureReal_empty]
  · intro hq
    have ha : ∀ᵐ r ∂(μ : Measure ℝ), r ∈ Iic q := by
      filter_upwards [hBound] with r hr
      exact hr.2.trans hq
    rw [Measure.real, (mem_ae_iff_prob_eq_one measurableSet_Iic).mp ha, ENNReal.toReal_one]

theorem quantileRadiusLaw_eq_squaredRadiusLaw (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    quantileRadiusLaw ν = squaredRadiusLaw ν := by
  have hBQ : ∀ᵐ r ∂(quantileRadiusLaw ν : Measure ℝ), r ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ r ∂Measure.map (unitRadialQuantile ν) (volume : Measure I), r ∈ Icc (0 : ℝ) 1
    apply (ae_map_iff (unitRadialQuantile_measurable ν hBound hRatio).aemeasurable measurableSet_Icc).mpr
    exact ae_of_all _ (unitRadialQuantile_mem ν hBound hRatio)
  have hBR : ∀ᵐ r ∂(squaredRadiusLaw ν : Measure ℝ), r ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ r ∂Measure.map (fun z : ℂ => ‖z‖ ^ 2) (ν : Measure ℂ), r ∈ Icc (0 : ℝ) 1
    apply (ae_map_iff (by fun_prop : Measurable (fun z : ℂ => ‖z‖ ^ 2)).aemeasurable measurableSet_Icc).mpr
    filter_upwards [hBound] with z hz
    exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic
  intro q
  apply (measureReal_eq_measureReal_iff (μ := (quantileRadiusLaw ν : Measure ℝ))
    (ν := (squaredRadiusLaw ν : Measure ℝ)) (s := Iic q) (t := Iic q)).mp
  by_cases hq0 : q < 0
  · rw [(probability_real_Iic_of_unit_bound _ hBQ).1 hq0,
      (probability_real_Iic_of_unit_bound _ hBR).1 hq0]
  · by_cases hq1 : 1 ≤ q
    · rw [(probability_real_Iic_of_unit_bound _ hBQ).2 hq1,
        (probability_real_Iic_of_unit_bound _ hBR).2 hq1]
    · rw [quantileRadiusLaw_real_Iic_unit ν hBound hRatio ⟨(not_lt.mp hq0), (not_le.mp hq1).le⟩,
        squaredRadiusLaw_real_Iic]

theorem uniform_quantile_radial_pressure (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    (t : ℝ) :
    (∫ p : I, radialPressureKernel t (unitRadialQuantile ν p)) = radialLogPressure ν t := by
  have hm : Measurable (radialPressureKernel t) := by unfold radialPressureKernel; fun_prop
  have hQ : (∫ r : ℝ, radialPressureKernel t r ∂(quantileRadiusLaw ν : Measure ℝ)) =
      ∫ p : I, radialPressureKernel t (unitRadialQuantile ν p) := by
    exact integral_map (unitRadialQuantile_measurable ν hBound hRatio).aemeasurable hm.aestronglyMeasurable
  have hR : (∫ r : ℝ, radialPressureKernel t r ∂(squaredRadiusLaw ν : Measure ℝ)) =
      ∫ z : ℂ, radialPressureKernel t (‖z‖ ^ 2) ∂(ν : Measure ℂ) := by
    exact integral_map (by fun_prop : Measurable (fun z : ℂ => ‖z‖ ^ 2)).aemeasurable hm.aestronglyMeasurable
  rw [← hQ, quantileRadiusLaw_eq_squaredRadiusLaw ν hBound hRatio, hR]
  rfl

end EllipticLaw.Section5
