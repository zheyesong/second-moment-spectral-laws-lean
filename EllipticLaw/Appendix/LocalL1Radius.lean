module

public import EllipticLaw.Basic

/-! # Integer-disk local L1 convergence controls every finite radius -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem local_L1_real_radius_of_integer (f : ℕ → ℂ → ℝ)
    (hi : ∀ n r : ℕ, IntegrableOn (f n) (Metric.closedBall (0 : ℂ) (r : ℝ)))
    (hconv : ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ), |f n z|)
      atTop (nhds 0)) (T : ℝ) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) T, |f n z|) atTop (nhds 0) := by
  obtain ⟨r, hr⟩ := exists_nat_ge T
  apply squeeze_zero (fun n => integral_nonneg (fun z => abs_nonneg _)) _ (hconv r)
  intro n
  exact integral_mono_measure
    (Measure.restrict_mono_set volume (Metric.closedBall_subset_closedBall hr))
    (ae_of_all _ (fun z => abs_nonneg _)) (hi n r).abs

end EllipticLaw
