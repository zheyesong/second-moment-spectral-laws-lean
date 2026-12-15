module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Convergence of continuous expectations under a common second-moment bound -/

@[expose] public section
noncomputable section
open scoped Topology BoundedContinuousFunction
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realClip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem abs_realClip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |realClip R x| ≤ R := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem realClip_error_le_square {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x-realClip R x| ≤ x^2/R := by
  by_cases hx : x < -R
  · rw [realClip, min_eq_right (by linarith), max_eq_left hx.le,
      abs_of_nonpos (by linarith)]
    apply (le_div_iff₀ hR).mpr
    nlinarith [sq_nonneg (x+R)]
  · by_cases hx' : R < x
    · rw [realClip, min_eq_left hx'.le, max_eq_right (by linarith),
        abs_of_nonneg (by linarith)]
      apply (le_div_iff₀ hR).mpr
      nlinarith [sq_nonneg (x-R)]
    · rw [realClip, min_eq_right (le_of_not_gt hx'), max_eq_right (le_of_not_gt hx),
        sub_self, abs_zero]
      positivity

def clippedContinuous {E : Type*} [TopologicalSpace E] (F : E → ℝ) (hF : Continuous F)
    {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => realClip R (F x), by unfold realClip; fun_prop⟩
    (2*R) (fun x y => by
      change |realClip R (F x)-realClip R (F y)| ≤ 2*R
      exact (abs_sub _ _).trans (by linarith [abs_realClip_le hR (F x),abs_realClip_le hR (F y)]))

theorem integral_realClip_error_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {F : E → ℝ}
    (hi : Integrable F μ) (hi2 : Integrable (fun x => F x^2) μ)
    {R : ℝ} (hR : 0 < R) (hm : AEStronglyMeasurable (fun x => realClip R (F x)) μ) :
    |(∫ x, F x ∂μ)-(∫ x, realClip R (F x) ∂μ)| ≤ (∫ x, F x^2 ∂μ)/R := by
  have hc : Integrable (fun x => realClip R (F x)) μ :=
    (integrable_const R).mono' hm (ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs] using abs_realClip_le hR.le (F x)))
  rw [← integral_sub hi hc]
  have hn := norm_integral_le_integral_norm (fun x => F x-realClip R (F x)) (μ := μ)
  simp only [Real.norm_eq_abs] at hn
  exact hn.trans (by
    have hh := integral_mono (hi.sub hc).norm (hi2.div_const R)
      (fun x => by
        change |F x-realClip R (F x)| ≤ F x^2/R
        exact realClip_error_le_square hR (F x))
    simpa only [Pi.sub_apply,integral_div] using! hh)

theorem integral_tendsto_of_weak_uniform_square {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hweak : Tendsto μ atTop (nhds ν)) {F : E → ℝ} (hF : Continuous F)
    (hi : ∀ n, Integrable F (μ n)) (hi2 : ∀ n, Integrable (fun x => F x^2) (μ n))
    (hν : Integrable F ν) (hν2 : Integrable (fun x => F x^2) ν)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, F x^2 ∂μ n) ≤ C)
    (hboundν : (∫ x, F x^2 ∂ν) ≤ C) :
    Tendsto (fun n => ∫ x, F x ∂μ n) atTop (nhds (∫ x, F x ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R := 8*(C+1)/ε
  have hR : 0 < R := by dsimp only [R]; positivity
  let G := clippedContinuous F hF hR.le
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) G
  have htail : C/R < ε/4 := by
    dsimp only [R]
    rw [div_div_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 8*(C+1))).mpr
    nlinarith
  filter_upwards [Metric.tendsto_nhds.mp hG (ε/2) (by positivity)] with n hn
  have h1 := (integral_realClip_error_le (μ n) (F := F) (hi n) (hi2 n) hR
    G.continuous.measurable.aestronglyMeasurable).trans
      (div_le_div_of_nonneg_right (hbound n) hR.le)
  have h2 := (integral_realClip_error_le (ν:Measure E) (F := F) hν hν2 hR
    G.continuous.measurable.aestronglyMeasurable).trans
      (div_le_div_of_nonneg_right hboundν hR.le)
  rw [Real.dist_eq] at hn ⊢
  change |(∫ x, realClip R (F x) ∂μ n)-(∫ x, realClip R (F x) ∂ν)| < ε/2 at hn
  have ht1 := abs_sub_le (∫ x, F x ∂μ n) (∫ x, realClip R (F x) ∂μ n) (∫ x, F x ∂ν)
  have ht2 := abs_sub_le (∫ x, realClip R (F x) ∂μ n) (∫ x, realClip R (F x) ∂ν) (∫ x, F x ∂ν)
  rw [abs_sub_comm (∫ x, realClip R (F x) ∂ν)] at ht2
  linarith

end EllipticLaw
