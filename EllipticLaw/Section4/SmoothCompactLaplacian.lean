module

public import EllipticLaw.Section4.DiskLaplacianSupport
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Continuity, compact support, and bounds for classical test Laplacians -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_measurable {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (diskAverage R f) := by
  letI : IsProbabilityMeasure (diskProbabilityMeasure R) := diskProbabilityMeasure_probability hR
  have hm : Measurable (fun p : ℂ × ℂ => f (p.2 + p.1)) :=
    hf.comp (measurable_snd.add measurable_fst)
  have hh : Measurable (fun z : ℂ => ∫ h, f (z + h) ∂diskProbabilityMeasure R) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  simpa only [← diskAverage_eq_integral_diskProbabilityMeasure hR] using hh

theorem diskLaplacianApproximation_measurable {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ)
    (hf : Measurable f) : Measurable (diskLaplacianApproximation R f) :=
  ((diskAverage_measurable hR f hf).sub hf).const_mul _

theorem smooth_classical_laplacian_continuous (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (Laplacian.laplacian f) := by
  have hD : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  fun_prop

theorem classical_laplacian_tsupport_subset (f : ℂ → ℝ) :
    tsupport (Laplacian.laplacian f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  exact hx (laplacian_zero_outside_tsupport f x hn)

theorem classical_laplacian_hasCompactSupport (f : ℂ → ℝ) (hs : HasCompactSupport f) :
    HasCompactSupport (Laplacian.laplacian f) :=
  hs.of_isClosed_subset isClosed_closure (classical_laplacian_tsupport_subset f)

theorem compact_smooth_classical_laplacian_bound (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |Laplacian.laplacian f z| ≤ M := by
  obtain ⟨M, hM⟩ := (smooth_classical_laplacian_continuous f hf).bounded_above_of_compact_support
    (classical_laplacian_hasCompactSupport f hs)
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  have hh : |Laplacian.laplacian f z| ≤ M := by simpa only [Real.norm_eq_abs] using hM z
  exact hh.trans (le_max_left _ _)

end EllipticLaw.Section4
