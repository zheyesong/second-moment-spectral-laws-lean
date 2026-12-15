module

public import EllipticLaw.Appendix.FunctionalEntropy
public import EllipticLaw.Appendix.LawMixtures

/-! # Appendix A.5: entropy comparison under a bounded density ratio -/

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem functionalEntropy_le_of_measure_le_posMean {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ℝ≥0) (hD : μ ≤ D • ν) {g : Ω → ℝ} (hgn : ∀ x, 0 ≤ g x)
    (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (hlμ : Integrable (fun x => g x * Real.log (g x)) μ)
    (hlν : Integrable (fun x => g x * Real.log (g x)) ν) (hm : 0 < ∫ x, g x ∂ν) :
    functionalEntropy μ g ≤ (D : ℝ) * functionalEntropy ν g := by
  have hi := entropyGap_integrable ν hgν hlν hm
  have hh := integral_mono_measure hD
    (ae_of_all (D • ν) (fun x => entropyGap_nonneg (hgn x) hm)) hi.smul_measure_nnreal
  rw [integral_smul_nnreal_measure] at hh
  simp only [NNReal.smul_def, smul_eq_mul] at hh
  calc
    _ ≤ ∫ x, entropyGap (g x) (∫ y, g y ∂ν) ∂μ :=
      functionalEntropy_le_integral_gap μ hgμ hlμ (ae_of_all μ hgn) hm
    _ ≤ (D : ℝ) * ∫ x, entropyGap (g x) (∫ y, g y ∂ν) ∂ν := hh
    _ = _ := by rw [← functionalEntropy_eq_integral_mean_gap ν hgν hlν hm]

theorem functionalEntropy_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ℝ≥0) (hD : μ ≤ D • ν) {g : Ω → ℝ} (hgn : ∀ x, 0 ≤ g x)
    (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (hlμ : Integrable (fun x => g x * Real.log (g x)) μ)
    (hlν : Integrable (fun x => g x * Real.log (g x)) ν) :
    functionalEntropy μ g ≤ (D : ℝ) * functionalEntropy ν g := by
  by_cases hm : (∫ x, g x ∂ν) = 0
  · have hzν := (integral_eq_zero_iff_of_nonneg hgn hgν).mp hm
    have hzμ : ∀ᵐ x ∂μ, g x = 0 := ae_mono hD (ae_smul_measure hzν D)
    rw [functionalEntropy_zero_of_ae_zero μ hzμ, functionalEntropy_zero_of_ae_zero ν hzν, mul_zero]
  · have hp : 0 < ∫ x, g x ∂ν := lt_of_le_of_ne (integral_nonneg hgn) (Ne.symm hm)
    exact functionalEntropy_le_of_measure_le_posMean μ ν D hD hgn hgμ hgν hlμ hlν hp

theorem integral_le_div_of_smul_measure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (c : ℝ≥0) (hc : 0 < c) (hlo : c • ν ≤ μ)
    {e : Ω → ℝ} (hen : ∀ x, 0 ≤ e x) (heμ : Integrable e μ) :
    (∫ x, e x ∂ν) ≤ (∫ x, e x ∂μ) / (c : ℝ) := by
  have hh := integral_mono_measure hlo (ae_of_all μ hen) heμ
  rw [integral_smul_nnreal_measure] at hh
  simp only [NNReal.smul_def, smul_eq_mul] at hh
  apply (le_div_iff₀ (show (0 : ℝ) < c from hc)).mpr
  simpa only [mul_comm] using hh

theorem entropy_energy_bounded_perturbation {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c D : ℝ≥0) (hc : 0 < c) (hlo : c • ν ≤ μ) (hhi : μ ≤ D • ν)
    {g e : Ω → ℝ} (hgn : ∀ x, 0 ≤ g x) (hen : ∀ x, 0 ≤ e x)
    (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (hlμ : Integrable (fun x => g x * Real.log (g x)) μ)
    (hlν : Integrable (fun x => g x * Real.log (g x)) ν)
    (heμ : Integrable e μ) {K : ℝ} (hK : 0 ≤ K)
    (hbase : functionalEntropy ν g ≤ K * ∫ x, e x ∂ν) :
    functionalEntropy μ g ≤ ((D : ℝ) / (c : ℝ)) * K * ∫ x, e x ∂μ := by
  have hEnt := functionalEntropy_le_of_measure_le μ ν D hhi hgn hgμ hgν hlμ hlν
  have hEnergy := integral_le_div_of_smul_measure_le μ ν c hc hlo hen heμ
  calc
    _ ≤ (D : ℝ) * (K * ∫ x, e x ∂ν) :=
      hEnt.trans (mul_le_mul_of_nonneg_left hbase D.coe_nonneg)
    _ = ((D : ℝ) * K) * ∫ x, e x ∂ν := by ring
    _ ≤ ((D : ℝ) * K) * ((∫ x, e x ∂μ) / (c : ℝ)) :=
      mul_le_mul_of_nonneg_left hEnergy (mul_nonneg D.coe_nonneg hK)
    _ = _ := by ring

end EllipticLaw
