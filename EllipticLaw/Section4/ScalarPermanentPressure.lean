module

public import EllipticLaw.Section4.ExponentialPartitionConvexity
public import EllipticLaw.Section4.PrincipalExpansion
public import EllipticLaw.Section4.ActivityComparison

/-! # The scalar pressure H_N: exact radial identity, convexity and Lipschitz bounds -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def scalarPermanentPressure (S : Profile ι) (t : ℝ) : ℝ :=
  Real.log (Matrix.permanent (activityMatrix S (fun _ => Real.exp t))) / Fintype.card ι

theorem permanentPressure_zero_diagonal_radial (S : Profile ι) {z w : ℂ} (hzw : ‖z‖ = ‖w‖) :
    permanentPressure S (fun _ => 0) z = permanentPressure S (fun _ => 0) w := by
  have hq : diagonalActivity (fun _ : ι => 0) z = diagonalActivity (fun _ : ι => 0) w := by
    funext i
    simp only [diagonalActivity, sub_zero, hzw]
  exact congrArg (fun q => Real.log (Matrix.permanent (activityMatrix S q)) / (2 * Fintype.card ι)) hq

theorem scalarPermanentPressure_eq_twice_pressure (S : Profile ι) (t : ℝ) :
    scalarPermanentPressure S t = 2 * permanentPressure S (fun _ => 0) (Real.exp (t / 2) : ℂ) := by
  have hq : diagonalActivity (fun _ : ι => 0) (Real.exp (t / 2) : ℂ) = fun _ => Real.exp t := by
    funext i
    simp only [diagonalActivity, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold scalarPermanentPressure permanentPressure
  rw [hq]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem scalarPermanentPressure_increment_bounds (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ scalarPermanentPressure S b - scalarPermanentPressure S a ∧
      scalarPermanentPressure S b - scalarPermanentPressure S a ≤ b - a := by
  have hh := log_activity_permanent_ratio_bounds S (fun _ => Real.exp a) (fun _ => Real.exp b)
    hS (fun _ => Real.exp_pos _) (fun _ => Real.exp_le_exp.mpr hab)
  simp only [Real.log_div (Real.exp_pos b).ne' (Real.exp_pos a).ne', Real.log_exp,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have he : scalarPermanentPressure S b - scalarPermanentPressure S a =
      (Real.log (Matrix.permanent (activityMatrix S (fun _ => Real.exp b))) -
        Real.log (Matrix.permanent (activityMatrix S (fun _ => Real.exp a)))) / Fintype.card ι := by
    unfold scalarPermanentPressure
    ring
  rw [he]
  refine ⟨div_nonneg hh.1 hn.le, (div_le_iff₀ hn).mpr ?_⟩
  simpa only [mul_comm] using! hh.2

theorem scalarPermanentPressure_monotone (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    Monotone (scalarPermanentPressure S) := fun _ _ hab =>
  sub_nonneg.mp (scalarPermanentPressure_increment_bounds S hS hab).1

theorem scalarPermanentPressure_lipschitz (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    LipschitzWith 1 (scalarPermanentPressure S) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total a b with hab | hba
  · have hh := scalarPermanentPressure_increment_bounds S hS hab
    rw [abs_of_nonpos (by linarith : scalarPermanentPressure S a - scalarPermanentPressure S b ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hh := scalarPermanentPressure_increment_bounds S hS hba
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hh.2

end

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem scalarPermanentPressure_exponential_expansion (S : Profile ι) (t : ℝ) :
    scalarPermanentPressure S t =
      exponentialLogPartition (fun I : Finset ι => permanentOn S I)
        (fun I : Finset ι => (Iᶜ.card : ℝ)) t / Fintype.card ι := by
  unfold scalarPermanentPressure exponentialLogPartition weightTotal exponentialWeights
  rw [permanent_activity_principal_expansion]
  congr 2
  apply Finset.sum_congr rfl
  intro I _
  simp only [Finset.prod_const, ← Real.exp_nat_mul]

theorem scalarPermanentPressure_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ConvexOn ℝ Set.univ (scalarPermanentPressure S) := by
  have hPos : ∃ I : Finset ι, 0 < permanentOn S I := ⟨∅, by simp⟩
  have hh := exponentialLogPartition_convex (fun I : Finset ι => permanentOn S I)
    (fun I : Finset ι => (Iᶜ.card : ℝ)) (permanentOn_nonneg hS) hPos
  have he : scalarPermanentPressure S = fun t => (Fintype.card ι : ℝ)⁻¹ *
      exponentialLogPartition (fun I : Finset ι => permanentOn S I)
        (fun I : Finset ι => (Iᶜ.card : ℝ)) t := by
    funext t
    rw [scalarPermanentPressure_exponential_expansion]
    ring
  rw [he]
  simpa only [smul_eq_mul] using!
    ConvexOn.smul (show 0 ≤ (Fintype.card ι : ℝ)⁻¹ by positivity) hh

end EllipticLaw.Section4
