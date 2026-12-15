module

public import EllipticLaw.Appendix.EntropyTwoMarginals
public import EllipticLaw.Appendix.EntropyBoundedConvergence

/-! # The two-marginal entropy inequality for bounded nonnegative functions -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem nonnegative_entropy_two_marginals {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Ω × Ξ → ℝ} (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ p, 0 ≤ G p) (hhi : ∀ p, G p ≤ B) :
    (∫ p, G p * Real.log (G p) ∂μ.prod ν) +
        (∫ p, G p ∂μ.prod ν) * Real.log (∫ p, G p ∂μ.prod ν) ≥
      (∫ x, (∫ y, G (x, y) ∂ν) * Real.log (∫ y, G (x, y) ∂ν) ∂μ) +
        ∫ y, (∫ x, G (x, y) ∂μ) * Real.log (∫ x, G (x, y) ∂μ) ∂ν := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → Ω × Ξ → ℝ := fun n p => G p + eps n
  let r : ℕ → Ω → ℝ := fun n x => ∫ y, F n (x, y) ∂ν
  let c : ℕ → Ξ → ℝ := fun n y => ∫ x, F n (x, y) ∂μ
  have heps : ∀ n, 0 < eps n := by intro n; dsimp [eps]; positivity
  have heps1 : ∀ n, eps n ≤ 1 := by
    intro n
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    linarith [Nat.cast_nonneg n (α := ℝ)]
  have hepslim : Tendsto eps atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF : ∀ n, Measurable (F n) := fun n => hG.add measurable_const
  have hFl : ∀ n p, eps n ≤ F n p := fun n p => by dsimp [F]; linarith [hlo p]
  have hFn : ∀ n p, 0 ≤ F n p := fun n p => (heps n).le.trans (hFl n p)
  have hFh : ∀ n p, F n p ≤ B + 1 := fun n p => by dsimp [F]; linarith [hhi p, heps1 n]
  have hlim : ∀ p, Tendsto (fun n => F n p) atTop (nhds (G p)) := by
    intro p
    simpa only [add_zero] using tendsto_const_nhds.add hepslim
  have hrrange : ∀ n x, eps n ≤ r n x ∧ r n x ≤ B + 1 := by
    intro n x
    exact positive_bounded_integral_range ν ((hF n).comp (by fun_prop)) (heps n)
      (fun y => hFl n (x, y)) (fun y => hFh n (x, y))
  have hcrange : ∀ n y, eps n ≤ c n y ∧ c n y ≤ B + 1 := by
    intro n y
    exact positive_bounded_integral_range μ ((hF n).comp (by fun_prop)) (heps n)
      (fun x => hFl n (x, y)) (fun x => hFh n (x, y))
  have hr : ∀ n, Measurable (r n) := fun n => (hF n).stronglyMeasurable.integral_prod_right'.measurable
  have hc : ∀ n, Measurable (c n) := fun n => (hF n).stronglyMeasurable.integral_prod_left'.measurable
  have hrlim : ∀ x, Tendsto (fun n => r n x) atTop (nhds (∫ y, G (x, y) ∂ν)) := by
    intro x
    exact (entropy_bounded_integral_convergence ν (fun n => (hF n).comp (by fun_prop))
      (by linarith : 0 ≤ B + 1) (fun n y => hFn n (x, y)) (fun n y => hFh n (x, y))
      (fun y => hlim (x, y))).1
  have hclim : ∀ y, Tendsto (fun n => c n y) atTop (nhds (∫ x, G (x, y) ∂μ)) := by
    intro y
    exact (entropy_bounded_integral_convergence μ (fun n => (hF n).comp (by fun_prop))
      (by linarith : 0 ≤ B + 1) (fun n x => hFn n (x, y)) (fun n x => hFh n (x, y))
      (fun x => hlim (x, y))).1
  have hrg := entropy_bounded_integral_convergence μ hr (by linarith : 0 ≤ B + 1)
    (fun n x => (heps n).le.trans (hrrange n x).1) (fun n x => (hrrange n x).2) hrlim
  have hcg := entropy_bounded_integral_convergence ν hc (by linarith : 0 ≤ B + 1)
    (fun n y => (heps n).le.trans (hcrange n y).1) (fun n y => (hcrange n y).2) hclim
  have hfg := entropy_bounded_integral_convergence (μ.prod ν) hF (by linarith : 0 ≤ B + 1) hFn hFh hlim
  have htotal := Real.continuous_mul_log.continuousAt.tendsto.comp hfg.1
  apply le_of_tendsto_of_tendsto (hrg.2.add hcg.2) (hfg.2.add htotal)
  apply Eventually.of_forall
  intro n
  exact entropy_two_marginals μ ν (hF n) (heps n) (hFl n) (hFh n)

end EllipticLaw
