module

public import EllipticLaw.Appendix.SemicircleMoments
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Compactly supported moment convergence implies convergence of continuous tests

A single interval supports all measures. Weierstrass approximation and the
probability normalization then pass moment convergence to continuous functions.
The approximating measures need only be probability measures eventually.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_of_continuousOn_ae_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : Integrable f μ := by
  have hh : IntegrableOn f (Set.Icc a b) μ := hf.integrableOn_Icc
  change Integrable f (μ.restrict (Set.Icc a b)) at hh
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hh

theorem integral_polynomial_eq_moment_sum (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (p : Polynomial ℝ) :
    (∫ x, p.eval x ∂μ) = ∑ k ∈ p.support, p.coeff k * ∫ x : ℝ, x ^ k ∂μ := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k hk
    exact (integrable_of_continuousOn_ae_Icc μ hs (by fun_prop :
      ContinuousOn (fun x : ℝ => x ^ k) (Set.Icc a b))).const_mul _

theorem abs_integral_sub_integral_le_ae_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {δ : ℝ}
    (hδ : ∀ᵐ x ∂μ, |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ δ := by
  have hn := norm_integral_le_integral_norm (fun x => f x - g x) (μ := μ)
  rw [integral_sub hf hg] at hn
  have hb := integral_mono_ae (hf.sub hg).norm (integrable_const δ)
    (by simpa only [Real.norm_eq_abs] using! hδ)
  simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hn hb
  exact hn.trans hb

theorem continuous_test_integral_tendsto_of_compact_moments
    (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [∀ n, IsFiniteMeasure (μ n)] [IsProbabilityMeasure ν]
    {a b : ℝ} (hμ : ∀ n, ∀ᵐ x ∂μ n, x ∈ Set.Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hmom : ∀ k : ℕ, Tendsto (fun n => ∫ x : ℝ, x ^ k ∂μ n) atTop
      (nhds (∫ x : ℝ, x ^ k ∂ν)))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (nhds (∫ x, f x ∂ν)) := by
  have hpoly (p : Polynomial ℝ) : Tendsto (fun n => ∫ x, p.eval x ∂μ n) atTop
      (nhds (∫ x, p.eval x ∂ν)) := by
    simp_rw [integral_polynomial_eq_moment_sum (μ := μ _) (hμ _),
      integral_polynomial_eq_moment_sum ν hν]
    exact tendsto_finsetSum _ (fun k hk => (hmom k).const_mul (p.coeff k))
  have hfi (n : ℕ) := integrable_of_continuousOn_ae_Icc (μ n) (hμ n) hf
  have hfν := integrable_of_continuousOn_ae_Icc ν hν hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / 3) he3
  have hpi (n : ℕ) := integrable_of_continuousOn_ae_Icc (μ n) (hμ n) p.continuous.continuousOn
  have hpν := integrable_of_continuousOn_ae_Icc ν hν p.continuous.continuousOn
  have hνBound : |(∫ x, p.eval x ∂ν) - ∫ x, f x ∂ν| ≤ ε / 3 := by
    apply abs_integral_sub_integral_le_ae_bound ν hpν hfν
    filter_upwards [hν] with x hx
    exact (hp x hx).le
  filter_upwards [hprob, (Metric.tendsto_nhds.mp (hpoly p)) (ε / 3) he3] with n hn hpn
  have := hn
  have hμBound : |(∫ x, f x ∂μ n) - ∫ x, p.eval x ∂μ n| ≤ ε / 3 := by
    apply abs_integral_sub_integral_le_ae_bound (μ n) (hfi n) (hpi n)
    filter_upwards [hμ n] with x hx
    simpa only [abs_sub_comm] using! (hp x hx).le
  have ht1 := abs_sub_le (∫ x, f x ∂μ n) (∫ x, p.eval x ∂μ n) (∫ x, f x ∂ν)
  have ht2 := abs_sub_le (∫ x, p.eval x ∂μ n) (∫ x, p.eval x ∂ν) (∫ x, f x ∂ν)
  rw [Real.dist_eq] at hpn ⊢
  linarith

end EllipticLaw
