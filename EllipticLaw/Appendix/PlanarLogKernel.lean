module

public import EllipticLaw.Appendix.EllipticPotentialIntegrability
public import EllipticLaw.Appendix.SmallBallNegativeMoments

/-! # Uniform planar bounds for the negative logarithmic kernel

These bounds are independent of the position of the singularity. They are
foundations for local potential estimates, not a potential-to-measure theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem planar_sub_smallBall (w : ℂ) :
    HasPowerSmallBall (volume : Measure ℂ) (fun z => z - w) Real.pi 2 := by
  intro t ht _
  have hs : {z : ℂ | ‖z - w‖ ≤ t} = Metric.closedBall w t := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  rw [hs, Complex.volume_closedBall, Real.rpow_two,
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow ht.le]
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  exact le_of_eq (mul_comm _ _)

theorem planar_negative_log_integrable_bound (w : ℂ) :
    Integrable (fun z => logCutoffGap 1 (z - w)) (volume : Measure ℂ) ∧
      (∫ z : ℂ, logCutoffGap 1 (z - w)) ≤ Real.pi / 2 := by
  have hh := (planar_sub_smallBall w).logCutoffGap_integrable_bound
    (measurable_id.sub measurable_const) Real.pi_pos.le (by norm_num : (0 : ℝ) < 2)
    (δ := 1) zero_lt_one le_rfl
  simpa only [Real.one_rpow, mul_one] using! hh

theorem planar_negative_log_restrict_bound (w : ℂ) (s : Set ℂ) :
    Integrable (fun z => logCutoffGap 1 (z - w)) (volume.restrict s) ∧
      (∫ z in s, logCutoffGap 1 (z - w)) ≤ Real.pi / 2 := by
  have hh := planar_negative_log_integrable_bound w
  refine ⟨hh.1.mono_measure Measure.restrict_le_self, ?_⟩
  apply le_trans ?_ hh.2
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun z => logCutoffGap_nonneg 1 (z - w))) hh.1

theorem negative_log_square_le_inverse_excess (z : ℂ) :
    logCutoffGap 1 z ^ 2 ≤ 2 * negativeMomentExcess 1 z := by
  by_cases hl : 0 ≤ Real.log ‖z‖
  · simp only [logCutoffGap, Real.log_one, zero_sub, max_eq_left (neg_nonpos.mpr hl),
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (le_max_left _ _)
  · have hl0 : Real.log ‖z‖ ≤ 0 := (le_of_not_ge hl)
    have hn : 0 < ‖z‖ := by
      apply lt_of_le_of_ne (norm_nonneg z)
      intro hz
      rw [← hz, Real.log_zero] at hl
      exact hl le_rfl
    have he := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hl0)
    rw [Real.exp_neg, Real.exp_log hn] at he
    have hm : ‖z‖⁻¹ - 1 ≤ negativeMomentExcess 1 z := by
      simpa only [negativeMomentExcess, neg_mul, one_mul, Real.rpow_neg_one] using!
        (le_max_right 0 (‖z‖⁻¹ - 1))
    simp only [logCutoffGap, Real.log_one, zero_sub, max_eq_right (neg_nonneg.mpr hl0)]
    nlinarith

theorem planar_inverse_excess_integrable_bound (w : ℂ) :
    Integrable (fun z => negativeMomentExcess 1 (z - w)) (volume : Measure ℂ) ∧
      (∫ z : ℂ, negativeMomentExcess 1 (z - w)) ≤
        Real.pi * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-2 : ℝ) := by
  have ht : IntegrableOn (fun t : ℝ => Real.pi * (t + 1) ^ (-2 : ℝ)) (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : -(1 : ℝ) < 0)).const_mul Real.pi
  have hm : Measurable (fun z : ℂ => negativeMomentExcess 1 (z - w)) :=
    (negativeMomentExcess_measurable 1).comp (measurable_id.sub measurable_const)
  have hh := integrable_tail_integrable_bound (volume : Measure ℂ) hm
    (fun z => le_max_left _ _) ht
    (fun t ht => mul_nonneg Real.pi_pos.le (Real.rpow_nonneg (by linarith) _))
    (fun t ht => by simpa only [div_one] using!
      negativeMomentExcess_tail (planar_sub_smallBall w) (by norm_num : (0 : ℝ) < 1) ht)
  simpa only [neg_div, div_one, integral_const_mul] using! hh

theorem planar_negative_log_square_integrable_bound (w : ℂ) :
    Integrable (fun z => logCutoffGap 1 (z - w) ^ 2) (volume : Measure ℂ) ∧
      (∫ z : ℂ, logCutoffGap 1 (z - w) ^ 2) ≤
        2 * (Real.pi * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-2 : ℝ)) := by
  have hh := planar_inverse_excess_integrable_bound w
  have hi : Integrable (fun z => logCutoffGap 1 (z - w) ^ 2) (volume : Measure ℂ) :=
    (hh.1.const_mul 2).mono_nonneg
      (((logCutoffGap_measurable 1).comp (measurable_id.sub measurable_const)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun z => sq_nonneg _))
      (ae_of_all _ (fun z => negative_log_square_le_inverse_excess (z - w)))
  refine ⟨hi, ?_⟩
  have hb := integral_mono hi (hh.1.const_mul 2) (fun z => negative_log_square_le_inverse_excess (z - w))
  rw [integral_const_mul] at hb
  linarith [hh.2]

theorem integral_one_add_rpow_neg_two :
    (∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-2 : ℝ)) = 1 := by
  have hd (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => -((t + 1) ^ (-1 : ℝ))) ((x + 1) ^ (-2 : ℝ)) x := by
    have hx0 : 0 ≤ x := hx
    have hn : x + 1 ≠ 0 := ne_of_gt (by linarith)
    have hh := (((hasDerivAt_id x).add_const 1).rpow_const
      (p := (-1 : ℝ)) (Or.inl hn)).neg
    simpa only [id_eq, Pi.neg_apply, one_mul, neg_one_mul, neg_neg,
      show (-1 : ℝ) - 1 = -2 by norm_num] using! hh
  have hi : IntegrableOn (fun t : ℝ => (t + 1) ^ (-2 : ℝ)) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : -(1 : ℝ) < 0)
  have ht : Tendsto (fun t : ℝ => -((t + 1) ^ (-1 : ℝ))) atTop (nhds 0) := by
    have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_id)).neg
    simpa only [neg_zero] using! hh
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  simpa only [zero_add, Real.one_rpow, neg_neg, zero_sub] using! hh

theorem planar_negative_log_square_integrable_bound_two_pi (w : ℂ) :
    Integrable (fun z => logCutoffGap 1 (z - w) ^ 2) (volume : Measure ℂ) ∧
      (∫ z : ℂ, logCutoffGap 1 (z - w) ^ 2) ≤ 2 * Real.pi := by
  simpa only [integral_one_add_rpow_neg_two, mul_one] using!
    planar_negative_log_square_integrable_bound w

end EllipticLaw
