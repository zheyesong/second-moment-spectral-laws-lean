module

public import EllipticLaw.Section4.SmoothedEntryLimits
public import EllipticLaw.Section4.ComplexNormalizationError
public import EllipticLaw.Section4.EntryCoupling

/-! # Unit-variance bounded approximants with a concrete convergent coupling -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def normalizedSmoothedEntryValue (L : CenteredUnitLaw) (m : ℕ) (p : SmoothedEntryCoordinates) : ℂ :=
  normalizeComplexValue (smoothedEntryLaw L m) (smoothedEntryValue m p)

theorem normalizedSmoothedEntryValue_measurable (L : CenteredUnitLaw) (m : ℕ) :
    Measurable (normalizedSmoothedEntryValue L m) :=
  (normalizeComplexValue_measurable _).comp (smoothedEntryValue_measurable m)

theorem normalizedSmoothedEntryValue_measurePreserving (L : CenteredUnitLaw) (m : ℕ) :
    MeasurePreserving (normalizedSmoothedEntryValue L m) (smoothedEntryBaseMeasure L m) (normalizedSmoothedEntryLaw L m).law := by
  have hN : MeasurePreserving (normalizeComplexValue (smoothedEntryLaw L m))
      (smoothedEntryLaw L m) (normalizedSmoothedEntryLaw L m).law :=
    ⟨normalizeComplexValue_measurable _, rfl⟩
  exact hN.comp (smoothedEntryValue_measurePreserving L m)

def normalizedSmoothedEntryCoupling (L : CenteredUnitLaw) (m : ℕ) : EntryCoupling L (normalizedSmoothedEntryLaw L m) where
  law := (smoothedEntryBaseMeasure L m).map (fun p => (smoothedEntryOriginal p, normalizedSmoothedEntryValue L m p))
  probability := (Measure.isProbabilityMeasure_map_iff
    ((smoothedEntryOriginal_measurePreserving L m).measurable.prodMk (normalizedSmoothedEntryValue_measurable L m)).aemeasurable).mpr inferInstance
  fst_law := by
    rw [Measure.map_map measurable_fst ((smoothedEntryOriginal_measurePreserving L m).measurable.prodMk (normalizedSmoothedEntryValue_measurable L m))]
    exact (smoothedEntryOriginal_measurePreserving L m).map_eq
  snd_law := by
    rw [Measure.map_map measurable_snd ((smoothedEntryOriginal_measurePreserving L m).measurable.prodMk (normalizedSmoothedEntryValue_measurable L m))]
    exact (normalizedSmoothedEntryValue_measurePreserving L m).map_eq

theorem normalizedSmoothedEntryCoupling_meanSquare_eq (L : CenteredUnitLaw) (m : ℕ) :
    (normalizedSmoothedEntryCoupling L m).meanSquare =
      ∫ p, ‖smoothedEntryOriginal p - normalizedSmoothedEntryValue L m p‖ ^ 2 ∂smoothedEntryBaseMeasure L m := by
  unfold EntryCoupling.meanSquare normalizedSmoothedEntryCoupling
  exact integral_map (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 2)
    ((smoothedEntryOriginal_measurePreserving L m).measurable.prodMk (normalizedSmoothedEntryValue_measurable L m)).aemeasurable (by fun_prop)

theorem normalizedSmoothedEntryCoupling_meanSquare_bound (L : CenteredUnitLaw) (m : ℕ) :
    (normalizedSmoothedEntryCoupling L m).meanSquare ≤
      4 * smoothedEntryMeanSquare L m + 4 * ‖complexMean (smoothedEntryLaw L m)‖ ^ 2 +
        2 * (complexStdDev (smoothedEntryLaw L m) - 1) ^ 2 := by
  have hσ := complexStdDev_pos _ (smoothedEntryLaw_variance_pos L m)
  have hvar : (∫ p, ‖smoothedEntryValue m p - complexMean (smoothedEntryLaw L m)‖ ^ 2 ∂smoothedEntryBaseMeasure L m) =
      complexStdDev (smoothedEntryLaw L m) ^ 2 := by
    calc
      _ = ∫ z : ℂ, ‖z - complexMean (smoothedEntryLaw L m)‖ ^ 2 ∂smoothedEntryLaw L m :=
        integral_comp_measurePreserving (smoothedEntryValue_measurePreserving L m) (g := fun z : ℂ => ‖z - complexMean (smoothedEntryLaw L m)‖ ^ 2) (by fun_prop)
      _ = _ := (Real.sq_sqrt (complexVariance_nonneg _)).symm
  rw [normalizedSmoothedEntryCoupling_meanSquare_eq]
  exact meanSquare_normalization_error _ (smoothedEntryOriginal_memLp L m) (smoothedEntryValue_memLp L m)
    (complexMean (smoothedEntryLaw L m)) hσ hvar

theorem normalizedSmoothedEntryCoupling_meanSquare_tendsto_zero (L : CenteredUnitLaw) :
    Tendsto (fun m => (normalizedSmoothedEntryCoupling L m).meanSquare) atTop (nhds 0) := by
  have hh := ((smoothedEntryMeanSquare_tendsto_zero L).const_mul 4).add
    (((smoothedEntryLaw_mean_tendsto L).norm.pow 2).const_mul 4)
  have hσ := ((smoothedEntryLaw_stdDev_tendsto L).sub_const 1).pow 2
  have hB := hh.add (hσ.const_mul 2)
  simp only [norm_zero, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hB
  exact squeeze_zero (fun m => (normalizedSmoothedEntryCoupling L m).meanSquare_nonneg)
    (normalizedSmoothedEntryCoupling_meanSquare_bound L) hB

end EllipticLaw.Section4
