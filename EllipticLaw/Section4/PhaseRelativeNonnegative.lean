module

public import EllipticLaw.Section4.PhaseMomentFunctions

/-! # The relative fourth moment is nonnegative off the diagonal centers -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phaseRelativeFourthMoment_nonneg_off_centers (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R) (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    0 ≤ phaseRelativeFourthMoment L w S a z := by
  have hq (i : ι) : 0 < diagonalActivity a z i := sq_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i)))
  have hM := activity_permanent_pos S _ hS hq
  have hSq := affinePhase_second_square_le_fourth L hR w S (fun i => z - a i) hS
  simp_rw [← randomPolynomialValue_eq_affinePhase] at hSq
  have hRatio : 1 ≤ phaseFourthMoment L w S a z /
      Matrix.permanent (activityMatrix S (diagonalActivity a z)) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hM)).mpr (by simpa only [one_mul] using! hSq)
  exact div_nonneg (Real.log_nonneg hRatio) (Nat.cast_nonneg _)

theorem phaseRelativeFourthMoment_nonneg_ae (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R) (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    ∀ᵐ z ∂(volume : Measure ℂ), 0 ≤ phaseRelativeFourthMoment L w S a z := by
  have hh : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ a i :=
    ae_all_iff.mpr (fun i => Measure.ae_ne (volume : Measure ℂ) (a i))
  filter_upwards [hh] with z hz
  exact phaseRelativeFourthMoment_nonneg_off_centers L hR w S a hS hz

end EllipticLaw.Section4
