module
public import EllipticLaw.Section4.PointwisePotentialKernel

/-! # A continuous representative identifies the logarithmic potential pointwise -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

theorem measureLogPotential_eq_continuous_representative (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (p : ℂ → ℝ) (hp : Measurable p) (heq : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν)
    (z : ℂ) (hc : ContinuousAt p z) :
    Integrable (fun w => Real.log ‖z - w‖) ν ∧ measureLogPotential ν z = p z := by
  let C := fun w : ℂ => Real.log (1 + ‖z‖) + Real.log (1 + ‖w‖)
  let f := fun n w => C w - diskLogPotential (potentialRecoveryRadius n) (w - z)
  have hC : Integrable C ν := (integrable_const _).add (log_one_add_norm_integrable ν hLog)
  have hf (n : ℕ) : Integrable (f n) ν :=
    hC.sub (logmoment_measure_diskLogPotential_integrable ν hLog z (potentialRecoveryRadius_pos n))
  have hnon (n : ℕ) (w : ℂ) : 0 ≤ f n w :=
    sub_nonneg.mpr (diskLogPotential_positive_majorant (potentialRecoveryRadius_pos n)
      (potentialRecoveryRadius_le_one n) z w)
  have hInt (n : ℕ) : (∫ w, f n w ∂ν) = (∫ w, C w ∂ν) - diskAverage (potentialRecoveryRadius n) p z := by
    rw [integral_sub hC (logmoment_measure_diskLogPotential_integrable ν hLog z (potentialRecoveryRadius_pos n)),
      ← diskAverage_logmoment_measureLogPotential ν hLog z (potentialRecoveryRadius_pos n),
      diskAverage_congr_planar_ae heq]
  have hlim := (tendsto_const_nhds (x := ∫ w, C w ∂ν)).sub (diskAverage_tendsto_at_continuity p hp z hc
    potentialRecoveryRadius potentialRecoveryRadius_pos potentialRecoveryRadius_tendsto)
  have hlim' : Tendsto (fun n => ∫ w, f n w ∂ν) atTop (nhds ((∫ w, C w ∂ν) - p z)) := by
    simpa only [hInt] using hlim
  have hm : ν.real {z} = 0 := by
    by_contra hm
    have hmpos : 0 < ν.real {z} := lt_of_le_of_ne (measureReal_nonneg) (Ne.symm hm)
    have hsingle (n : ℕ) : ν.real {z} * (C z + (n : ℝ) + 1 / 2) ≤ ∫ w, f n w ∂ν := by
      have h := setIntegral_le_integral (s := ({z} : Set ℂ)) (hf n) (ae_of_all _ (hnon n))
      rw [integral_singleton, smul_eq_mul] at h
      change ν.real {z} * (C z - diskLogPotential (potentialRecoveryRadius n) (z - z)) ≤ _ at h
      rw [sub_self, diskLogPotential_zero_recovery] at h
      convert h using 1 <;> ring
    have ht : Tendsto (fun n : ℕ => ν.real {z} * (C z + (n : ℝ) + 1 / 2)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hmpos).mpr
        (tendsto_atTop_add_const_right _ (1 / 2)
          (tendsto_atTop_add_const_left _ (C z) (tendsto_natCast_atTop_atTop (R := ℝ))))
    exact not_tendsto_atTop_of_tendsto_nhds hlim' (tendsto_atTop_mono hsingle ht)
  have hm0 : ν {z} = 0 := by
    exact (measureReal_eq_zero_iff (measure_ne_top ν {z})).mp hm
  have hne : ∀ᵐ w ∂ν, w ≠ z := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using hm0
  let F := fun w : ℂ => C w - Real.log ‖w - z‖
  have hlimF : ∀ᵐ w ∂ν, Tendsto (fun n => f n w) atTop (nhds (F w)) := by
    filter_upwards [hne] with w hw
    exact tendsto_const_nhds.sub (diskLogPotential_recovery_tendsto (sub_ne_zero.mpr hw))
  have hnorm (n : ℕ) : (∫ w, ‖f n w‖ ∂ν) = ∫ w, f n w ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ (fun w => Real.norm_of_nonneg (hnon n w))
  have hFi : Integrable F ν := integrable_of_ae_limit_and_integral_norm_limit ν f F hf hlimF
    _ (by simpa only [hnorm] using hlim')
  have hFnon : ∀ᵐ w ∂ν, 0 ≤ F w := by
    filter_upwards [hlimF] with w hw
    exact ge_of_tendsto' hw (fun n => hnon n w)
  have hdom : ∀ n, ∀ᵐ w ∂ν, ‖f n w‖ ≤ F w := by
    intro n
    filter_upwards [hne] with w hw
    rw [Real.norm_of_nonneg (hnon n w)]
    have hk := diskLogSmoothingKernel_nonneg_off_zero (potentialRecoveryRadius_pos n) (sub_ne_zero.mpr hw)
    rw [← diskLogPotential_sub_log_eq_kernel (potentialRecoveryRadius_pos n)] at hk
    dsimp only [f, F]
    linarith
  have hconv := tendsto_integral_of_dominated_convergence F
    (fun n => (hf n).aestronglyMeasurable) hFi hdom hlimF
  have hval : (∫ w, F w ∂ν) = (∫ w, C w ∂ν) - p z := tendsto_nhds_unique hconv hlim'
  have hki : Integrable (fun w => Real.log ‖w - z‖) ν := by
    have hh := hC.sub hFi
    change Integrable (fun w => C w - (C w - Real.log ‖w - z‖)) ν at hh
    simpa only [sub_sub_cancel] using hh
  have hki' : Integrable (fun w => Real.log ‖z - w‖) ν := by
    simpa only [norm_sub_rev] using hki
  refine ⟨hki', ?_⟩
  have hv := integral_sub hC hki
  change (∫ w, F w ∂ν) = (∫ w, C w ∂ν) - (∫ w, Real.log ‖w - z‖ ∂ν) at hv
  unfold measureLogPotential
  simp_rw [norm_sub_rev z]
  linarith

end EllipticLaw.Section4
