module

public import EllipticLaw.Appendix.WeakConvergenceL2
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Passing exponential moment bounds through weak convergence -/

@[expose] public section
noncomputable section
open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_nonneg_le_of_weak_upper {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hweak : Tendsto μ atTop (nhds ν)) {G : E → ℝ}
    (hG : Continuous G) (hGn : ∀ x, 0 ≤ G x)
    (hi : ∀ n, Integrable G (μ n)) {b : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hb : Tendsto b atTop (nhds a)) (hbound : ∀ n, (∫ x, G x ∂μ n) ≤ b n) :
    Integrable G ν ∧ (∫ x, G x ∂ν) ≤ a := by
  have hport := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hG hGn (fun U hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU)
  have hlin : (∫⁻ x, ENNReal.ofReal (G x) ∂ν) ≤ ENNReal.ofReal a := by
    apply hport.trans
    have hlim : Tendsto (fun n => ENNReal.ofReal (b n)) atTop (nhds (ENNReal.ofReal a)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
    rw [← hlim.liminf_eq]
    apply liminf_le_liminf (Eventually.of_forall (fun n => ?_))
      (by exact ⟨0, Eventually.of_forall (fun _ => zero_le)⟩)
      (by exact isCoboundedUnder_ge_of_le atTop (fun _ => le_top))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ hGn)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hν : Integrable G ν := ⟨hG.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hGn)).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hν,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ hGn)] at hlin
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hGn),ENNReal.toReal_ofReal ha] using! hh

theorem mgf_bound_of_weak_limit {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hweak : Tendsto μ atTop (nhds ν)) {F : E → ℝ} (hF : Continuous F)
    (hmean : Tendsto (fun n => ∫ x, F x ∂μ n) atTop (nhds (∫ x, F x ∂ν)))
    (t K : ℝ) (hi : ∀ n, Integrable (fun x => Real.exp (t*F x)) (μ n))
    (hbound : ∀ n, Real.log (mgf F (μ n) t) ≤ t*(∫ x, F x ∂μ n)+K*t^2) :
    Integrable (fun x => Real.exp (t*F x)) ν ∧
      mgf F ν t ≤ Real.exp (t*(∫ x, F x ∂ν)+K*t^2) := by
  apply integral_nonneg_le_of_weak_upper μ ν hweak
    ((continuous_const.mul hF).rexp) (fun _ => (Real.exp_pos _).le) hi
    (Real.exp_pos _).le (((hmean.const_mul t).add_const (K*t^2)).rexp)
  intro n
  have hh := Real.exp_le_exp.mpr (hbound n)
  rw [Real.exp_log (mgf_pos (hi n))] at hh
  exact hh

end EllipticLaw
