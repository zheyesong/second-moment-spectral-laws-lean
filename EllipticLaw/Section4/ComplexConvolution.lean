module

public import EllipticLaw.Section4.IndependentComplexConcentration
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Independent planar smoothing and its concentration and density bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def complexConvolution (μ ν : Measure ℂ) : Measure ℂ :=
  (μ.prod ν).map (fun p : ℂ × ℂ => p.1 + p.2)

instance complexConvolution_probability (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (complexConvolution μ ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem complexConvolution_concentration (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : ℝ) : concentrationFunction (complexConvolution μ ν) r ≤ concentrationFunction μ r := by
  apply ciSup_le
  intro w
  have hsingle (a : ℂ) : (μ.prod ν) {p : ℂ × ℂ | ‖p.1 - a‖ ≤ r} ≤
      ENNReal.ofReal (concentrationFunction μ r) := by
    have hh := measure_le_ofReal_concentration μ r a
    rw [← (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
      Measure.map_apply measurable_fst (show MeasurableSet {z : ℂ | ‖z - a‖ ≤ r} by measurability)] at hh
    rw [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq] at hh
    exact hh
  have hh := independent_complex_add_concentration (μ.prod ν) measurable_fst measurable_snd
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id) hsingle w
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (concentrationFunction_nonneg μ r)] at ht
  change (complexConvolution μ ν).real {z | ‖z - w‖ ≤ r} ≤ _
  rw [complexConvolution, map_measureReal_apply (by fun_prop)
    (show MeasurableSet {z : ℂ | ‖z - w‖ ≤ r} by measurability)]
  exact ht

theorem complexConvolution_density_bound (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ≥0∞} (hD : ν ≤ D • (volume : Measure ℂ)) : complexConvolution μ ν ≤ D • (volume : Measure ℂ) := by
  apply Measure.le_iff.mpr
  intro A hA
  let E : Set (ℂ × ℂ) := (fun p : ℂ × ℂ => p.1 + p.2) ⁻¹' A
  have hE : MeasurableSet E := hA.preimage (by fun_prop)
  have hsec (x : ℂ) (_ : x ∈ Set.univ) : ν (Prod.mk x ⁻¹' E) ≤ D * (volume : Measure ℂ) A := by
    change ν ((fun y : ℂ => x + y) ⁻¹' A) ≤ _
    calc
      _ ≤ (D • (volume : Measure ℂ)) ((fun y : ℂ => x + y) ⁻¹' A) := hD _
      _ = _ := by
        rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply (by fun_prop) hA, map_add_left_eq_self]
  have hh := product_fiber_measure_bound μ ν hE MeasurableSet.univ
    (show E ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hsec
  rw [complexConvolution, Measure.map_apply (by fun_prop) hA]
  simpa only [measure_univ, one_mul, Measure.smul_apply, smul_eq_mul] using hh

theorem complexConvolution_memLp (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun z : ℂ => z) 2 μ) (hν : MemLp (fun z : ℂ => z) 2 ν) :
    MemLp (fun z : ℂ => z) 2 (complexConvolution μ ν) := by
  unfold complexConvolution
  apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

theorem complexConvolution_mean (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℂ => z) μ) (hν : Integrable (fun z : ℂ => z) ν) :
    (∫ z : ℂ, z ∂complexConvolution μ ν) = (∫ z : ℂ, z ∂μ) + ∫ z : ℂ, z ∂ν := by
  have hmap : (∫ z : ℂ, z ∂complexConvolution μ ν) = ∫ p : ℂ × ℂ, p.1 + p.2 ∂(μ.prod ν) := by
    unfold complexConvolution
    exact integral_map (f := fun z : ℂ => z) (by fun_prop) (by fun_prop)
  have h₁ : Integrable (fun p : ℂ × ℂ => p.1) (μ.prod ν) := hμ.comp_fst ν
  have h₂ : Integrable (fun p : ℂ × ℂ => p.2) (μ.prod ν) := hν.comp_snd μ
  have he₁ : (∫ p : ℂ × ℂ, p.1 ∂(μ.prod ν)) = ∫ z : ℂ, z ∂μ :=
    integral_comp_measurePreserving measurePreserving_fst hμ.aestronglyMeasurable
  have he₂ : (∫ p : ℂ × ℂ, p.2 ∂(μ.prod ν)) = ∫ z : ℂ, z ∂ν :=
    integral_comp_measurePreserving measurePreserving_snd hν.aestronglyMeasurable
  rw [hmap, integral_add h₁ h₂, he₁, he₂]

theorem complexConvolution_norm_bound (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B C : ℝ} (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ B) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ C) :
    ∀ᵐ z ∂complexConvolution μ ν, ‖z‖ ≤ B + C := by
  unfold complexConvolution
  apply (ae_map_iff (by fun_prop) (by measurability)).mpr
  have h₁ := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hμ
  have h₂ := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hν
  filter_upwards [h₁, h₂] with p hp hq
  exact (norm_add_le p.1 p.2).trans (add_le_add hp hq)

end EllipticLaw.Section4
