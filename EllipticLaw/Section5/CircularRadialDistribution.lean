module

public import EllipticLaw.Section4.CircularPressureTarget

/-! # The squared-radius distribution of uniform disk area -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

theorem circular_squaredRadiusDistribution {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    squaredRadiusDistribution (circularProbabilityMeasure : Measure ℂ) q = q := by
  by_cases hlt : q < 1
  · have hr : Real.sqrt q < 1 :=
      (Real.sqrt_lt hq (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hlt)
    have hSet : {z : ℂ | ‖z‖ ^ 2 ≤ q} = Metric.closedBall 0 (Real.sqrt q) := by
      ext z
      simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hz
        nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q, norm_nonneg z]
      · intro hz
        nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q, norm_nonneg z]
    have hSub : Metric.closedBall (0 : ℂ) (Real.sqrt q) ⊆ Metric.ball 0 1 := by
      intro z hz
      exact lt_of_le_of_lt hz hr
    rw [squaredRadiusDistribution, hSet]
    change (diskProbabilityMeasure 1).real (Metric.closedBall 0 (Real.sqrt q)) = q
    rw [Measure.real, diskProbabilityMeasure, Measure.smul_apply,
      Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hSub,
      Complex.volume_closedBall]
    simp only [one_pow, mul_one, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.pi_pos.le,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg q), ENNReal.coe_toReal, NNReal.coe_real_pi,
      Real.sq_sqrt hq]
    field_simp
  · have he : q = 1 := le_antisymm hq1 (not_lt.mp hlt)
    subst q
    have ha : ∀ᵐ z ∂(circularProbabilityMeasure : Measure ℂ), ‖z‖ ^ 2 ≤ 1 := by
      filter_upwards [circularProbabilityMeasure_ae_norm_le] with z hz
      nlinarith [norm_nonneg z]
    change (circularProbabilityMeasure : Measure ℂ).real {z : ℂ | ‖z‖ ^ 2 ≤ 1} = 1
    rw [Measure.real, (mem_ae_iff_prob_eq_one
      (measurableSet_le (by fun_prop) measurable_const)).mp ha, ENNReal.toReal_one]

theorem circular_no_atom_zero : (circularProbabilityMeasure : Measure ℂ).real {0} = 0 := by
  rw [← squaredRadiusDistribution_zero]
  exact circular_squaredRadiusDistribution le_rfl zero_le_one

end EllipticLaw.Section5
