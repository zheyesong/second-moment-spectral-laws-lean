module

public import EllipticLaw.Section4.DiskTaylorPolynomial
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Uniform disk averaging converges to the classical planar Laplacian -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def diskLaplacianApproximation (R : ℝ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  (8 / R ^ 2) * (diskAverage R f x - f x)

theorem diskAverage_quadraticTaylor_error (f : ℂ → ℝ) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hRem : ∀ x h, |f (x + h) - quadraticTaylorPolynomial f x h| ≤ B * ‖h‖ ^ 3)
    {R : ℝ} (hR : 0 < R) (x : ℂ) :
    |diskAverage R f x - f x - (R ^ 2 / 8) * Laplacian.laplacian f x| ≤ B * R ^ 3 := by
  letI : IsProbabilityMeasure (diskProbabilityMeasure R) := diskProbabilityMeasure_probability hR
  have hiP := continuous_integrable_diskProbabilityMeasure hR (quadraticTaylorPolynomial f x)
    (by unfold quadraticTaylorPolynomial; fun_prop)
  have hiE : Integrable (fun h => f (x + h) - quadraticTaylorPolynomial f x h)
      (diskProbabilityMeasure R) := by
    apply Integrable.mono' (integrable_const (B * R ^ 3))
    · exact (hf.comp (continuous_const.add continuous_id)).measurable.aestronglyMeasurable.sub
        (by fun_prop)
    · filter_upwards [diskProbabilityMeasure_norm_bound R] with h hh
      rw [Real.norm_eq_abs]
      exact (hRem x h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hh 3) hB)
  have hiF : Integrable (fun h => f (x + h)) (diskProbabilityMeasure R) := by
    have hh := hiE.add hiP
    change Integrable (fun h => (f (x + h) - quadraticTaylorPolynomial f x h) +
      quadraticTaylorPolynomial f x h) (diskProbabilityMeasure R) at hh
    simpa only [sub_add_cancel] using hh
  have hInt := integral_sub hiF hiP
  change (∫ h, f (x + h) - quadraticTaylorPolynomial f x h ∂diskProbabilityMeasure R) =
    (∫ h, f (x + h) ∂diskProbabilityMeasure R) -
      ∫ h, quadraticTaylorPolynomial f x h ∂diskProbabilityMeasure R at hInt
  rw [integral_disk_quadraticTaylorPolynomial hR, ← diskAverage_eq_integral_diskProbabilityMeasure hR] at hInt
  have he : diskAverage R f x - f x - (R ^ 2 / 8) * Laplacian.laplacian f x =
      ∫ h, f (x + h) - quadraticTaylorPolynomial f x h ∂diskProbabilityMeasure R := by linarith
  rw [he, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (μ := diskProbabilityMeasure R)
    (f := fun h => f (x + h) - quadraticTaylorPolynomial f x h) (C := B * R ^ 3) (by
      filter_upwards [diskProbabilityMeasure_norm_bound R] with h hh
      rw [Real.norm_eq_abs]
      exact (hRem x h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hh 3) hB))
  simpa only [probReal_univ, mul_one] using hh

theorem diskLaplacianApproximation_error (f : ℂ → ℝ) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hRem : ∀ x h, |f (x + h) - quadraticTaylorPolynomial f x h| ≤ B * ‖h‖ ^ 3)
    {R : ℝ} (hR : 0 < R) (x : ℂ) :
    |diskLaplacianApproximation R f x - Laplacian.laplacian f x| ≤ 8 * B * R := by
  have hh := diskAverage_quadraticTaylor_error f hf B hB hRem hR x
  have he : diskLaplacianApproximation R f x - Laplacian.laplacian f x =
      (8 / R ^ 2) * (diskAverage R f x - f x - (R ^ 2 / 8) * Laplacian.laplacian f x) := by
    unfold diskLaplacianApproximation
    field_simp <;> ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 8 / R ^ 2)]
  calc
    _ ≤ (8 / R ^ 2) * (B * R ^ 3) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp <;> ring

theorem compact_smooth_diskLaplacian_error (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : ℂ,
      |diskLaplacianApproximation R f x - Laplacian.laplacian f x| ≤ C * R := by
  obtain ⟨B, hB, hRem⟩ := compact_smooth_quadraticTaylor_remainder f hf hs
  exact ⟨8 * B, by positivity, fun R hR x => diskLaplacianApproximation_error f hf.continuous B hB hRem hR x⟩

theorem compact_smooth_diskLaplacian_tendstoUniformly (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hZero : Tendsto R atTop (nhds 0)) :
    TendstoUniformly (fun n => diskLaplacianApproximation (R n) f) (Laplacian.laplacian f) atTop := by
  obtain ⟨C, hC, hh⟩ := compact_smooth_diskLaplacian_error f hf hs
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hz : Tendsto (fun n => C * R n) atTop (nhds 0) := by
    simpa only [mul_zero] using hZero.const_mul C
  filter_upwards [hz.eventually (eventually_lt_nhds hε)] with n hn
  intro x
  simpa only [Real.dist_eq, abs_sub_comm] using (hh (R n) (hR n) x).trans_lt hn

end EllipticLaw.Section4
