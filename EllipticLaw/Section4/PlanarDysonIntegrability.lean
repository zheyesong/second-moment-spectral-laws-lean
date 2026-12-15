module

public import EllipticLaw.Section4.DysonProfilePotential
public import EllipticLaw.Appendix.DiskLogKernel

/-! # Local integrability of the constructed planar zero-height potential -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integrable_of_real_sandwich {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f l u : X → ℝ} (hf : AEStronglyMeasurable f μ) (hl : Integrable l μ) (hu : Integrable u μ)
    (hb : ∀ᵐ x ∂μ, l x ≤ f x ∧ f x ≤ u x) : Integrable f μ := by
  apply (hl.norm.add hu.norm).mono' hf
  filter_upwards [hb] with x hx
  simp only [Real.norm_eq_abs, Pi.add_apply]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (l x), abs_nonneg (u x)]
  · linarith [le_abs_self (u x), abs_nonneg (l x)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalLogPressure (a : ι → ℂ) (z : ℂ) : ℝ :=
  (∑ i, Real.log (diagonalActivity a z i)) / (2 * Fintype.card ι)

theorem diagonalLogPressure_integrableOn_ball (a : ι → ℂ) (R : ℝ) :
    IntegrableOn (diagonalLogPressure a) (Metric.ball (0 : ℂ) R) := by
  have hi (i : ι) : IntegrableOn (fun z => Real.log (diagonalActivity a z i)) (Metric.ball (0 : ℂ) R) := by
    have hh := (log_norm_sub_integrableOn_ball (a i) R).const_mul 2
    have he : (fun z : ℂ => Real.log (diagonalActivity a z i)) = fun z => 2 * Real.log ‖z - a i‖ := by
      funext z
      rw [diagonalActivity, Real.log_pow]
      norm_num
    rw [he]
    exact hh
  exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).div_const _

theorem dysonProfilePotential_sandwich_ae (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) : ∀ᵐ z ∂(volume : Measure ℂ),
    diagonalLogPressure a z ≤ dysonProfilePotential S a hS z ∧
      dysonProfilePotential S a hS z ≤ finiteDysonPotential S (diagonalActivity a z) hS
        (fun i => sq_nonneg _) (by norm_num : (0 : ℝ) < 1) / (2 * Fintype.card ι) := by
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  rw [dysonProfilePotential_off_centers S a hS z hz]
  exact ⟨div_le_div_of_nonneg_right (zeroHeightDysonPotential_ge_log_activities S (diagonalActivity a z) hS hz) (by positivity),
    div_le_div_of_nonneg_right (zeroHeightDysonPotential_le_regularized S (diagonalActivity a z) hS hz (by norm_num : (0 : ℝ) < 1)) (by positivity)⟩

theorem dysonProfilePotential_integrableOn_ball (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) :
    IntegrableOn (dysonProfilePotential S a hS) (Metric.ball (0 : ℂ) R) := by
  have hu : IntegrableOn (fun z => finiteDysonPotential S (diagonalActivity a z) hS (fun i => sq_nonneg _)
      (by norm_num : (0 : ℝ) < 1) / (2 * Fintype.card ι)) (Metric.ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      (regularizedDysonProfilePotential_continuous S a hS (by norm_num : (0 : ℝ) < 1)).continuousOn).mono_set Metric.ball_subset_closedBall
  exact integrable_of_real_sandwich (dysonProfilePotential_aemeasurable S a hS).aestronglyMeasurable.restrict
    (diagonalLogPressure_integrableOn_ball a R) hu (ae_restrict_of_ae (dysonProfilePotential_sandwich_ae S a hS))

end EllipticLaw.Section4
