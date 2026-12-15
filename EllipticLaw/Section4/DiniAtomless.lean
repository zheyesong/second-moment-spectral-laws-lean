module

public import EllipticLaw.Section4.DiniNonconcentration

/-! # Dini laws have no atoms -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem dini_concentration_arbitrarily_small (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hD : HasDiniSmallBall μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ concentrationFunction μ r < ε := by
  by_contra h
  have hQ (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ε ≤ concentrationFunction μ r :=
    le_of_not_gt (fun hh => h ⟨r, hr.1, hr.2.le, hh⟩)
  have hi : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    apply (hD.const_mul ε⁻¹).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.1.le _), Real.rpow_neg_one]
    have hscalar : 1 ≤ ε⁻¹ * concentrationFunction μ r := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (one_le_div hε).mpr (hQ r hr)
    have hh := div_le_div_of_nonneg_right hscalar hr.1.le
    simpa only [one_div, mul_div_assoc] using hh
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hi
  norm_num at hh

theorem dini_noAtoms (μ : Measure ℂ) [IsProbabilityMeasure μ] (hD : HasDiniSmallBall μ) : NullSingletonClass μ := by
  refine ⟨fun w => ?_⟩
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr, _, hQ⟩ := dini_concentration_arbitrarily_small μ hD hε
  have hm : μ.real {w} ≤ concentrationFunction μ r := by
    refine (measureReal_mono (μ := μ) (s₂ := {z | ‖z - w‖ ≤ r}) ?_).trans
      (probability_le_concentrationFunction μ r w)
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change ‖z - z‖ ≤ r
    simpa only [sub_self, norm_zero] using hr.le
  simpa only [zero_add] using hm.trans hQ.le

theorem dini_ae_ne_value {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : Measurable F)
    (hD : HasDiniSmallBall (μ.map F)) (w : ℂ) : ∀ᵐ x ∂μ, F x ≠ w := by
  letI : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  letI : NullSingletonClass (μ.map F) := dini_noAtoms _ hD
  have hh := measure_singleton (μ := μ.map F) w
  rw [Measure.map_apply hF (measurableSet_singleton w)] at hh
  apply ae_iff.mpr
  simpa only [Set.preimage_singleton, not_not] using hh

end EllipticLaw.Section4
