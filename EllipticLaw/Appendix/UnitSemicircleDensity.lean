module

public import EllipticLaw.Appendix.SemicircleSqrtDensity
public import EllipticLaw.Appendix.DensityTransport
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! # Reflection of the positive density gives the unit-radius semicircle law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def positiveSemicircleENN : ℝ → ℝ≥0∞ :=
  (Set.Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (positiveSemicircleDensity u))

@[fun_prop] theorem positiveSemicircleENN_measurable : Measurable positiveSemicircleENN := by
  exact (by fun_prop : Measurable (fun u => ENNReal.ofReal (positiveSemicircleDensity u))).indicator
    measurableSet_Ioo

def unitSemicircleDensity (x : ℝ) : ℝ := (2 / Real.pi) * Real.sqrt (1 - x ^ 2)

@[fun_prop] theorem unitSemicircleDensity_measurable : Measurable unitSemicircleDensity := by
  unfold unitSemicircleDensity
  fun_prop

def unitSemicircleMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.map Real.sqrt semicircleSquareLaw +
    (2 : ℝ≥0∞)⁻¹ • Measure.map (fun x => -Real.sqrt x) semicircleSquareLaw

theorem map_sqrt_semicircleSquareLaw_global :
    Measure.map Real.sqrt semicircleSquareLaw = volume.withDensity positiveSemicircleENN := by
  rw [map_sqrt_semicircleSquareLaw, positiveSemicircleENN, withDensity_indicator measurableSet_Ioo]

theorem map_neg_positiveSemicircle_density :
    Measure.map (fun x => -Real.sqrt x) semicircleSquareLaw =
      volume.withDensity (fun y => positiveSemicircleENN (-y)) := by
  have hn : Measure.map (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) = volume :=
    (Measure.measurePreserving_neg volume).map_eq
  calc
    _ = Measure.map (MeasurableEquiv.neg ℝ) (Measure.map Real.sqrt semicircleSquareLaw) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [map_sqrt_semicircleSquareLaw_global,
        map_withDensity_measurableEquiv (MeasurableEquiv.neg ℝ) volume
          positiveSemicircleENN positiveSemicircleENN_measurable, hn]
      rfl

theorem unitSemicircle_density_split {x : ℝ} (hx : x ≠ 0) :
    (2 : ℝ≥0∞)⁻¹ * positiveSemicircleENN x +
      (2 : ℝ≥0∞)⁻¹ * positiveSemicircleENN (-x) = ENNReal.ofReal (unitSemicircleDensity x) := by
  have hh : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have he : positiveSemicircleDensity (-x) = positiveSemicircleDensity x := by
    simp [positiveSemicircleDensity]
  have hscale : (1 / 2 : ℝ) * positiveSemicircleDensity x = unitSemicircleDensity x := by
    unfold positiveSemicircleDensity unitSemicircleDensity
    ring
  by_cases hp : 0 < x
  · have hnm : -x ∉ Set.Ioo (0 : ℝ) 1 := by intro h; linarith [h.1]
    by_cases h1 : x < 1
    · simp only [positiveSemicircleENN, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hp, h1⟩), Set.indicator_of_notMem hnm,
        mul_zero, add_zero, hh, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hscale]
    · have hpm : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => h1 h.2
      have hs : Real.sqrt (1 - x ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
      simp [positiveSemicircleENN, hpm, hnm, unitSemicircleDensity, hs]
  · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    have hpm : x ∉ Set.Ioo (0 : ℝ) 1 := by intro h; linarith [h.1]
    by_cases h1 : -x < 1
    · simp only [positiveSemicircleENN, Set.indicator_of_notMem hpm,
        Set.indicator_of_mem (show -x ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, h1⟩), mul_zero, zero_add, he,
        hh, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hscale]
    · have hnm : -x ∉ Set.Ioo (0 : ℝ) 1 := fun h => h1 h.2
      have hs : Real.sqrt (1 - x ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
      simp [positiveSemicircleENN, hpm, hnm, unitSemicircleDensity, hs]

theorem unitSemicircleMeasure_density :
    unitSemicircleMeasure = volume.withDensity (fun x => ENNReal.ofReal (unitSemicircleDensity x)) := by
  rw [unitSemicircleMeasure, map_sqrt_semicircleSquareLaw_global, map_neg_positiveSemicircle_density,
    ← withDensity_smul _ positiveSemicircleENN_measurable,
    ← withDensity_smul _ (show Measurable (fun y => positiveSemicircleENN (-y)) by fun_prop),
    ← withDensity_add_left (positiveSemicircleENN_measurable.const_smul _)]
  apply withDensity_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
  exact unitSemicircle_density_split hx

theorem semicircleMeasure_eq_map_unit (b : ℝ) :
    semicircleMeasure b = Measure.map (fun x => semicircleScale b * x) unitSemicircleMeasure := by
  rw [unitSemicircleMeasure, Measure.map_add _ _ (by fun_prop),
    Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_neg, semicircleMeasure]

end EllipticLaw
