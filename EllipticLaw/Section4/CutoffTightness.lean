module

public import EllipticLaw.Section4.LocalPotentialRadius

/-! # Concrete cutoff tightness for fixed supports and weakly convergent measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diskCutoffTest (T : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (compactDiskCutoff T)
    (continuous_compactDiskCutoff T) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactDiskCutoff_nonneg T z)]
      exact compactDiskCutoff_le_one T z)

theorem cutoffDeficit_nat_tendsto (ν : Measure ℂ) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ => cutoffDeficit ν (n : ℝ)) atTop (nhds 0) := by
  have hPoint (z : ℂ) : Tendsto (fun n : ℕ => compactDiskCutoff (n : ℝ) z) atTop (nhds 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    have he : ∀ᶠ n : ℕ in atTop, compactDiskCutoff (n : ℝ) z = 1 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact compactDiskCutoff_eq_one (hN.trans (by exact_mod_cast hn))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact hn.symm
  have hh := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n : ℕ => (continuous_compactDiskCutoff (n : ℝ)).measurable.aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all ν (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactDiskCutoff_nonneg (n : ℝ) z)]
      exact compactDiskCutoff_le_one (n : ℝ) z)) (ae_of_all ν hPoint)
  have hIntegral : Tendsto (fun n : ℕ => ∫ z, compactDiskCutoff (n : ℝ) z ∂ν) atTop (nhds 1) := by
    simpa only [integral_const, probReal_univ, one_smul] using! hh
  simpa only [cutoffDeficit, sub_self] using!
    (tendsto_const_nhds (x := (1 : ℝ))).sub hIntegral

theorem uniformCutoffTight_of_common_norm_bound (ν : ℕ → Measure ℂ)
    [∀ n, IsProbabilityMeasure (ν n)] {B : ℝ} (hB : ∀ n, ∀ᵐ z ∂ν n, ‖z‖ ≤ B) :
    UniformCutoffTight ν := by
  intro η hη
  refine ⟨B, Eventually.of_forall (fun n => ?_)⟩
  simpa only [cutoffDeficit_eq_zero_of_norm_bound (ν n) (hB n)] using! hη

theorem uniformCutoffTight_of_weak_tendsto {ν : ℕ → ProbabilityMeasure ℂ} {ν₀ : ProbabilityMeasure ℂ}
    (hν : Tendsto ν atTop (nhds ν₀)) : UniformCutoffTight (fun n => (ν n : Measure ℂ)) := by
  intro η hη
  obtain ⟨k, hk⟩ := ((cutoffDeficit_nat_tendsto (ν₀ : Measure ℂ)).eventually
    (eventually_lt_nhds (show 0 < η / 2 by linarith))).exists
  refine ⟨(k : ℝ), ?_⟩
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (diskCutoffTest (k : ℝ))
  have hc : Tendsto (fun n => cutoffDeficit (ν n : Measure ℂ) (k : ℝ)) atTop
      (nhds (cutoffDeficit (ν₀ : Measure ℂ) (k : ℝ))) := by
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  exact hc.eventually (eventually_lt_nhds (hk.trans (by linarith)))

end EllipticLaw.Section4
