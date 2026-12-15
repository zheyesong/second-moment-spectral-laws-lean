module

public import EllipticLaw.Section4.DiskLaplacianApproximation

/-! # A common compact support for disk Laplacians of a compact test -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_zero_outside {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (T : ℝ)
    (hs : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → f z = 0) (x : ℂ)
    (hx : x ∉ Metric.closedBall (0 : ℂ) (T + R)) : diskAverage R f x = 0 := by
  rw [diskAverage_eq_integral_diskProbabilityMeasure hR]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_diskProbabilityMeasure_mem_ball R] with h hh
  apply hs
  have hx' : T + R < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hh' : ‖h‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  intro he
  have he' : ‖x + h‖ ≤ T := by simpa only [Metric.mem_closedBall, dist_zero_right] using he
  have hTri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
    have ht := norm_sub_le (x + h) h
    simpa only [add_sub_cancel_right] using ht
  linarith

theorem laplacian_zero_outside_tsupport (f : ℂ → ℝ) (x : ℂ) (hx : x ∉ tsupport f) :
    Laplacian.laplacian f x = 0 := by
  have hd : iteratedFDeriv ℝ 2 f x = 0 := by
    by_contra hn
    exact hx (support_iteratedFDeriv_subset 2 (by simpa only [Function.mem_support] using hn))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [hd, ContinuousMultilinearMap.zero_apply, add_zero]

theorem diskLaplacianApproximation_zero_outside {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ) (T : ℝ)
    (hs : ∀ z, z ∉ Metric.closedBall (0 : ℂ) T → f z = 0) (x : ℂ)
    (hx : x ∉ Metric.closedBall (0 : ℂ) (T + R)) : diskLaplacianApproximation R f x = 0 := by
  have hf0 : f x = 0 := hs x (fun he => hx
    (Metric.closedBall_subset_closedBall (by linarith : T ≤ T + R) he))
  simp only [diskLaplacianApproximation, diskAverage_zero_outside hR f T hs x hx, hf0, sub_self, mul_zero]

theorem diskLaplacian_common_support (f : ℂ → ℝ) (T : ℝ)
    (hs : tsupport f ⊆ Metric.closedBall (0 : ℂ) T)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (x : ℂ)
    (hx : x ∉ Metric.closedBall (0 : ℂ) (T + 1)) :
    diskLaplacianApproximation R f x = 0 ∧ Laplacian.laplacian f x = 0 := by
  have hOutside : x ∉ Metric.closedBall (0 : ℂ) (T + R) := fun he => hx
    (Metric.closedBall_subset_closedBall (by linarith : T + R ≤ T + 1) he)
  have hzero (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) T) : f z = 0 := by
    by_contra hn
    exact hz (hs (subset_closure (show z ∈ Function.support f from hn)))
  refine ⟨diskLaplacianApproximation_zero_outside hR f T hzero x hOutside, ?_⟩
  apply laplacian_zero_outside_tsupport
  intro he
  exact hx (Metric.closedBall_subset_closedBall (by linarith : T ≤ T + 1) (hs he))

end EllipticLaw.Section4
