module

public import EllipticLaw.Section4.ApproximationDiniBounds
public import EllipticLaw.Section4.RowReplacementTheorem

/-! # A common vanishing envelope for the actual row-replacement cost -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diniEnvelope_mono (μ : Measure ℂ) [IsProbabilityMeasure μ] (hD : HasDiniSmallBall μ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) : diniEnvelope μ s ≤ diniEnvelope μ t := by
  have ht : 0 ≤ t := hs.trans hst
  have hi := (dini_integrand_intervalIntegrable μ hD).mono_set (by
    rw [Set.uIcc_of_le ht, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl ht1)
  exact intervalIntegral.integral_mono_interval (a := 0) (b := s) (c := 0) (d := t)
    le_rfl hs hst (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact div_nonneg (concentrationFunction_nonneg μ r) hr.1.le) hi

theorem entryNoiseRadius_le_one (k : ℕ) : entryNoiseRadius k ≤ 1 := by
  unfold entryNoiseRadius
  apply (div_le_one (by positivity : 0 < (k : ℝ) + 1)).mpr
  linarith [Nat.cast_nonneg k (α := ℝ)]

def entryReplacementCutoff (k : ℕ) : ℝ := (entryNoiseRadius k / 4) ^ 2

theorem entryReplacementCutoff_pos (k : ℕ) : 0 < entryReplacementCutoff k := by
  unfold entryReplacementCutoff
  exact sq_pos_of_pos (div_pos (entryNoiseRadius_pos k) (by norm_num))

theorem sqrt_entryReplacementCutoff (k : ℕ) : Real.sqrt (entryReplacementCutoff k) = entryNoiseRadius k / 4 :=
  Real.sqrt_sq (div_nonneg (entryNoiseRadius_pos k).le (by norm_num))

theorem sqrt_entryReplacementCutoff_le_quarter (k : ℕ) : Real.sqrt (entryReplacementCutoff k) ≤ 1 / 4 := by
  rw [sqrt_entryReplacementCutoff]
  exact div_le_div_of_nonneg_right (entryNoiseRadius_le_one k) (by norm_num)

theorem entryReplacementCutoff_le_one (k : ℕ) : entryReplacementCutoff k ≤ 1 := by
  have hh := sqrt_entryReplacementCutoff_le_quarter k
  have hp := Real.sqrt_nonneg (entryReplacementCutoff k)
  nlinarith [Real.sq_sqrt (entryReplacementCutoff_pos k).le]

def approximationLogEnvelope (L : EntryLaw) (r₀ : ℝ) (k : ℕ) : ℝ :=
  6 * diniEnvelope L.law (entryNoiseRadius k) + linearDiniConstant r₀ * entryNoiseRadius k

theorem approximationLogEnvelope_tendsto_zero (L : EntryLaw) (r₀ : ℝ) :
    Tendsto (approximationLogEnvelope L r₀) atTop (nhds 0) := by
  have hmem (k : ℕ) : entryNoiseRadius k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(entryNoiseRadius_pos k).le, entryNoiseRadius_le_one k⟩
  have hΨ := diniEnvelope_tendsto_zero L.law L.dini hmem entryNoiseRadius_tendsto_zero
  simpa only [approximationLogEnvelope, mul_zero, add_zero] using!
    (hΨ.const_mul 6).add (entryNoiseRadius_tendsto_zero.const_mul (linearDiniConstant r₀))

theorem approximation_replacementBound_le_envelope (L : EntryLaw) (r₀ : ℝ) (m k : ℕ)
    (hD : ∀ δ ∈ Set.Icc (0 : ℝ) (1 / 4),
      diniEnvelope (boundedEntryApproximation L.toCenteredUnitLaw m).law δ ≤ 2 * diniEnvelope L.law (4 * δ)) :
    (boundedEntryApproximationCoupling L.toCenteredUnitLaw m).replacementBound r₀ (entryReplacementCutoff k) ≤
      approximationLogEnvelope L r₀ k +
        Real.sqrt (boundedEntryApproximationCoupling L.toCenteredUnitLaw m).meanSquare / entryReplacementCutoff k := by
  have hroot := sqrt_entryReplacementCutoff k
  have hΨ := diniEnvelope_mono L.law L.dini
    (Real.sqrt_nonneg (entryReplacementCutoff k))
    (by rw [hroot]; linarith [entryNoiseRadius_pos k] : Real.sqrt (entryReplacementCutoff k) ≤ entryNoiseRadius k)
    (entryNoiseRadius_le_one k)
  have hη := hD (Real.sqrt (entryReplacementCutoff k))
    ⟨Real.sqrt_nonneg _, sqrt_entryReplacementCutoff_le_quarter k⟩
  rw [hroot, show 4 * (entryNoiseRadius k / 4) = entryNoiseRadius k by ring] at hη
  unfold EntryCoupling.replacementBound linearDiniEnvelope approximationLogEnvelope
  rw [hroot] at hΨ ⊢
  nlinarith

end EllipticLaw.Section4
