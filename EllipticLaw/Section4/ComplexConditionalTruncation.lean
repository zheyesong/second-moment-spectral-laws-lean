module

public import EllipticLaw.Section4.EntryLaw
public import EllipticLaw.Section4.DiniPower
public import EllipticLaw.Appendix.ConditionalDensity
public import EllipticLaw.Appendix.TruncatedMoments
public import EllipticLaw.Appendix.CenteredRedraw

/-! # Conditional truncations of arbitrary complex entry laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def entryTruncationSet (m : ℕ) : Set ℂ := {z | ‖z‖ ≤ (m : ℝ)}

theorem entryTruncationSet_measurable (m : ℕ) : MeasurableSet (entryTruncationSet m) := by
  unfold entryTruncationSet
  measurability

theorem entryTruncationSet_monotone : Monotone entryTruncationSet := by
  intro m n hmn z hz
  change ‖z‖ ≤ (m : ℝ) at hz
  change ‖z‖ ≤ (n : ℝ)
  exact hz.trans (by exact_mod_cast hmn)

theorem entryTruncationSet_cover : (⋃ m, entryTruncationSet m) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  exact Set.mem_iUnion.mpr ⟨m, hm.le⟩

theorem entryTruncation_probability_tendsto (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Tendsto (fun m => μ.real (entryTruncationSet m)) atTop (nhds 1) :=
  exhaustion_probability_tendsto_one μ entryTruncationSet entryTruncationSet_measurable
    entryTruncationSet_monotone entryTruncationSet_cover

theorem entryTruncation_eventually_positive (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᶠ m in atTop, μ (entryTruncationSet m) ≠ 0 :=
  exhaustion_eventually_positive_mass μ entryTruncationSet entryTruncationSet_measurable
    entryTruncationSet_monotone entryTruncationSet_cover

theorem CenteredUnitLaw.truncation_redraw_meanSquare_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => ∫ p : ℂ × ℂ, ‖p.1 - redrawState (entryTruncationSet m) p‖ ^ 2
      ∂redrawCoupling L.law (entryTruncationSet m)) atTop (nhds 0) := by
  have hh := redraw_mean_square_tendsto_zero L.law entryTruncationSet entryTruncationSet_measurable
    entryTruncationSet_monotone entryTruncationSet_cover (f := fun z : ℂ => z) L.memLp
  simpa only using! hh

theorem CenteredUnitLaw.truncation_mean_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => ∫ z : ℂ, z ∂cond L.law (entryTruncationSet m)) atTop (nhds 0) := by
  simpa only [L.centered] using conditional_integral_exhaustion_tendsto L.law entryTruncationSet
    entryTruncationSet_measurable entryTruncationSet_monotone entryTruncationSet_cover L.integrable

theorem CenteredUnitLaw.truncation_secondMoment_tendsto (L : CenteredUnitLaw) :
    Tendsto (fun m => ∫ z : ℂ, ‖z‖ ^ 2 ∂cond L.law (entryTruncationSet m)) atTop (nhds 1) := by
  simpa only [L.variance] using conditional_integral_exhaustion_tendsto L.law entryTruncationSet
    entryTruncationSet_measurable entryTruncationSet_monotone entryTruncationSet_cover L.square_integrable

theorem conditional_concentration_bound (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (E : Set ℂ) (hE : MeasurableSet E) (hμE : μ E ≠ 0) (r : ℝ) :
    concentrationFunction (cond μ E) r ≤ concentrationFunction μ r / μ.real E := by
  have hp : 0 < μ.real E := ENNReal.toReal_pos hμE (measure_ne_top _ _)
  apply ciSup_le
  intro w
  change (cond μ E).real {z | ‖z - w‖ ≤ r} ≤ _
  calc
    _ = μ.real (E ∩ {z | ‖z - w‖ ≤ r}) / μ.real E := by
      rw [Measure.real_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [Measure.real_def, Measure.real_def]
      ring
    _ ≤ μ.real {z | ‖z - w‖ ≤ r} / μ.real E :=
      div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) hp.le
    _ ≤ _ := div_le_div_of_nonneg_right (probability_le_concentrationFunction μ r w) hp.le

theorem conditional_concentration_twice (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (E : Set ℂ) (hE : MeasurableSet E) (hhalf : 1 / 2 ≤ μ.real E) (r : ℝ) :
    concentrationFunction (cond μ E) r ≤ 2 * concentrationFunction μ r := by
  have hp : 0 < μ.real E := by linarith
  have hμE : μ E ≠ 0 := fun h => by simp only [Measure.real_def, h, ENNReal.toReal_zero] at hp; linarith
  refine (conditional_concentration_bound μ E hE hμE r).trans ?_
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hhalf (concentrationFunction_nonneg μ r)]

theorem entryTruncation_eventually_concentration_twice (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᶠ m in atTop, ∀ r : ℝ, concentrationFunction (cond μ (entryTruncationSet m)) r ≤ 2 * concentrationFunction μ r := by
  have hh := (entryTruncation_probability_tendsto μ).eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hh] with m hm
  exact conditional_concentration_twice μ _ (entryTruncationSet_measurable m) hm.le

end EllipticLaw.Section4
