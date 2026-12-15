module

public import EllipticLaw.Section4.SmoothedEntryTruncation
public import EllipticLaw.Appendix.MeanSquareMoments

/-! # The explicit smoothing coupling and its vanishing mean-square error -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

abbrev SmoothedEntryCoordinates := (ℂ × ℂ) × ℂ

def smoothedEntryBaseMeasure (L : CenteredUnitLaw) (m : ℕ) : Measure SmoothedEntryCoordinates :=
  (redrawCoupling L.law (entryTruncationSet (m + 2))).prod (diskProbabilityMeasure (entryNoiseRadius m))

instance smoothedEntryBaseMeasure_probability (L : CenteredUnitLaw) (m : ℕ) :
    IsProbabilityMeasure (smoothedEntryBaseMeasure L m) := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  haveI : IsProbabilityMeasure (cond L.law (entryTruncationSet (m + 2))) := entryTruncationLaw_probability L m
  unfold smoothedEntryBaseMeasure redrawCoupling
  infer_instance

def smoothedEntryOriginal (p : SmoothedEntryCoordinates) : ℂ := p.1.1
def smoothedEntryValue (m : ℕ) (p : SmoothedEntryCoordinates) : ℂ :=
  redrawState (entryTruncationSet (m + 2)) p.1 + p.2

theorem smoothedEntryValue_measurable (m : ℕ) : Measurable (smoothedEntryValue m) :=
  ((measurable_redrawState _ (entryTruncationSet_measurable _)).comp measurable_fst).add measurable_snd

theorem smoothedEntryOriginal_measurePreserving (L : CenteredUnitLaw) (m : ℕ) :
    MeasurePreserving smoothedEntryOriginal (smoothedEntryBaseMeasure L m) L.law := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  haveI : IsProbabilityMeasure (cond L.law (entryTruncationSet (m + 2))) := entryTruncationLaw_probability L m
  have hh : MeasurePreserving Prod.fst (redrawCoupling L.law (entryTruncationSet (m + 2))) L.law :=
    ⟨measurable_fst, redrawCoupling_original_map L.law _ (L.truncation_mass_ne_zero m)⟩
  exact hh.comp measurePreserving_fst

theorem smoothedEntryValue_measurePreserving (L : CenteredUnitLaw) (m : ℕ) :
    MeasurePreserving (smoothedEntryValue m) (smoothedEntryBaseMeasure L m) (smoothedEntryLaw L m) := by
  letI := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  haveI : IsProbabilityMeasure (cond L.law (entryTruncationSet (m + 2))) := entryTruncationLaw_probability L m
  haveI : IsProbabilityMeasure (redrawCoupling L.law (entryTruncationSet (m + 2))) := by
    unfold redrawCoupling
    infer_instance
  have hT := redrawState_measurePreserving L.law _ (entryTruncationSet_measurable _) (L.truncation_mass_ne_zero m)
  have hP := hT.prod (MeasurePreserving.id (diskProbabilityMeasure (entryNoiseRadius m)))
  have hS : MeasurePreserving (fun p : ℂ × ℂ => p.1 + p.2)
      ((entryTruncationLaw L m).prod (diskProbabilityMeasure (entryNoiseRadius m))) (smoothedEntryLaw L m) :=
    ⟨by fun_prop, rfl⟩
  exact hS.comp hP

theorem smoothedEntryOriginal_memLp (L : CenteredUnitLaw) (m : ℕ) :
    MemLp smoothedEntryOriginal 2 (smoothedEntryBaseMeasure L m) :=
  L.memLp.comp_measurePreserving (smoothedEntryOriginal_measurePreserving L m)

theorem smoothedEntryValue_memLp (L : CenteredUnitLaw) (m : ℕ) :
    MemLp (smoothedEntryValue m) 2 (smoothedEntryBaseMeasure L m) :=
  (smoothedEntryLaw_memLp L m).comp_measurePreserving (smoothedEntryValue_measurePreserving L m)

def smoothedEntryMeanSquare (L : CenteredUnitLaw) (m : ℕ) : ℝ :=
  ∫ p, ‖smoothedEntryOriginal p - smoothedEntryValue m p‖ ^ 2 ∂smoothedEntryBaseMeasure L m

theorem smoothedEntryMeanSquare_nonneg (L : CenteredUnitLaw) (m : ℕ) : 0 ≤ smoothedEntryMeanSquare L m :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem smoothedEntryMeanSquare_bound (L : CenteredUnitLaw) (m : ℕ) :
    smoothedEntryMeanSquare L m ≤
      2 * (∫ p : ℂ × ℂ, ‖p.1 - redrawState (entryTruncationSet (m + 2)) p‖ ^ 2
        ∂redrawCoupling L.law (entryTruncationSet (m + 2))) + 2 * entryNoiseRadius m ^ 2 := by
  let μ := redrawCoupling L.law (entryTruncationSet (m + 2))
  let ν := diskProbabilityMeasure (entryNoiseRadius m)
  letI : IsProbabilityMeasure ν := diskProbabilityMeasure_probability (entryNoiseRadius_pos m)
  haveI : IsProbabilityMeasure (cond L.law (entryTruncationSet (m + 2))) := entryTruncationLaw_probability L m
  haveI : IsProbabilityMeasure μ := by unfold μ redrawCoupling; infer_instance
  have hT : MemLp (redrawState (entryTruncationSet (m + 2))) 2 μ :=
    (entryTruncationLaw_memLp L m).comp_measurePreserving
      (redrawState_measurePreserving L.law _ (entryTruncationSet_measurable _) (L.truncation_mass_ne_zero m))
  have hF : MemLp (fun p : ℂ × ℂ => p.1 - redrawState (entryTruncationSet (m + 2)) p) 2 μ :=
    (L.memLp.comp_fst (cond L.law (entryTruncationSet (m + 2)))).sub hT
  have hG := diskProbabilityMeasure_memLp (entryNoiseRadius_pos m)
  have h₁ : MemLp (fun p : SmoothedEntryCoordinates => p.1.1 - redrawState (entryTruncationSet (m + 2)) p.1) 2 (μ.prod ν) :=
    hF.comp_fst ν
  have h₂ : MemLp (fun p : SmoothedEntryCoordinates => p.2) 2 (μ.prod ν) := hG.comp_snd μ
  have hh := mean_square_sub_bound (μ.prod ν) h₁ h₂
  have he (p : SmoothedEntryCoordinates) :
      (p.1.1 - redrawState (entryTruncationSet (m + 2)) p.1) - p.2 =
        smoothedEntryOriginal p - smoothedEntryValue m p := by
    unfold smoothedEntryOriginal smoothedEntryValue
    ring
  simp_rw [he] at hh
  have he₁ : (∫ p : SmoothedEntryCoordinates,
      ‖p.1.1 - redrawState (entryTruncationSet (m + 2)) p.1‖ ^ 2 ∂(μ.prod ν)) =
      ∫ p : ℂ × ℂ, ‖p.1 - redrawState (entryTruncationSet (m + 2)) p‖ ^ 2 ∂μ :=
    integral_comp_measurePreserving measurePreserving_fst (memLp_norm_square_integrable hF).aestronglyMeasurable
  have he₂ : (∫ p : SmoothedEntryCoordinates, ‖p.2‖ ^ 2 ∂(μ.prod ν)) = ∫ z : ℂ, ‖z‖ ^ 2 ∂ν :=
    integral_comp_measurePreserving measurePreserving_snd (memLp_norm_square_integrable hG).aestronglyMeasurable
  rw [he₁, he₂] at hh
  exact hh.trans (by linarith [diskProbabilityMeasure_secondMoment_le (entryNoiseRadius_pos m)])

theorem smoothedEntryMeanSquare_tendsto_zero (L : CenteredUnitLaw) :
    Tendsto (smoothedEntryMeanSquare L) atTop (nhds 0) := by
  have hT := L.truncation_redraw_meanSquare_tendsto.comp (tendsto_add_atTop_nat 2)
  have hB := (hT.const_mul 2).add ((entryNoiseRadius_tendsto_zero.pow 2).const_mul 2)
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hB
  exact squeeze_zero (smoothedEntryMeanSquare_nonneg L) (smoothedEntryMeanSquare_bound L) hB

end EllipticLaw.Section4
