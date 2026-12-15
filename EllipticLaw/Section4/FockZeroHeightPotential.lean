module

public import EllipticLaw.Section4.FockDysonPotentialIdentity
public import EllipticLaw.Section4.DysonProfilePotential
public import EllipticLaw.Section4.PlanarDysonIntegrability
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! # The zero-height actual operator potential, away from the finite diagonal set

The real representative is zero at diagonal centers. Elsewhere it is the infimum
of literal CFC trace-logs along decreasing positive heights. Brown-measure
existence is not assumed or encoded by this definition.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem normSq_deformation_eq_diagonalActivity (a : ι → ℂ) (z : ℂ) :
    (fun i => Complex.normSq (a i - z)) = diagonalActivity a z := by
  funext i
  rw [Complex.normSq_eq_norm_sq, norm_sub_rev]
  rfl

theorem fockRegularizedLogPotential_eq_activityDyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    fockRegularizedLogPotential S a η z =
      finiteDysonPotential S (diagonalActivity a z) hS (diagonalActivity_nonneg a z) hη /
        (2 * Fintype.card ι) := by
  have h := fockRegularizedLogPotential_eq_finiteDysonPotential S hS a z hη
  simpa only [normSq_deformation_eq_diagonalActivity] using h

def fockZeroHeightLogPotentialRepresentative (S : Profile ι) (a : ι → ℂ) (z : ℂ) : ℝ :=
  if ∀ i, a i ≠ z then ⨅ t : ℝ, fockRegularizedLogPotential S a (Real.exp (-t)) z else 0

theorem fockZeroHeightLogPotentialRepresentative_eq_dyson (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    fockZeroHeightLogPotentialRepresentative S a = dysonProfilePotential S a hS := by
  funext z
  have hiff : (∀ i, a i ≠ z) ↔ ∀ i, 0 < diagonalActivity a z i := by
    simp only [diagonalActivity, sq_pos_iff, norm_ne_zero_iff, sub_ne_zero, ne_comm]
  by_cases hz : ∀ i, 0 < diagonalActivity a z i
  · rw [fockZeroHeightLogPotentialRepresentative, if_pos (hiff.mpr hz),
      dysonProfilePotential_off_centers S a hS z hz]
    have he (t : ℝ) := fockRegularizedLogPotential_eq_activityDyson S hS a z (Real.exp_pos (-t))
    simp_rw [he]
    have hN : 0 < (2 * Fintype.card ι : ℝ) := by positivity
    have h := (OrderIso.divRight₀ (2 * Fintype.card ι : ℝ) hN).map_ciInf
      (logHeightDysonPotential_bddBelow S (diagonalActivity a z) hS hz)
    exact h.symm
  · rw [fockZeroHeightLogPotentialRepresentative, if_neg (fun h => hz (hiff.mp h)),
      dysonProfilePotential, dif_neg hz]

theorem fockRegularizedLogPotential_tendsto_zeroHeight (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, a i ≠ z) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n)
    (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => fockRegularizedLogPotential S a (η n) z) atTop
      (nhds (fockZeroHeightLogPotentialRepresentative S a z)) := by
  have hq : ∀ i, 0 < diagonalActivity a z i := by
    intro i
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i).symm))
  have he (n : ℕ) := fockRegularizedLogPotential_eq_activityDyson S hS a z (hη n)
  simp_rw [he]
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a,
    dysonProfilePotential_off_centers S a hS z hq]
  exact (finiteDysonPotential_tendsto_zeroHeight S (diagonalActivity a z) hS hq η hη hlim).div_const _

theorem fockZeroHeightLogPotentialRepresentative_aemeasurable (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    AEMeasurable (fockZeroHeightLogPotentialRepresentative S a) (volume : Measure ℂ) := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a]
  exact dysonProfilePotential_aemeasurable S a hS

theorem fockZeroHeightLogPotentialRepresentative_integrableOn_ball (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (R : ℝ) :
    IntegrableOn (fockZeroHeightLogPotentialRepresentative S a) (Metric.ball (0 : ℂ) R) := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a]
  exact dysonProfilePotential_integrableOn_ball S a hS R

theorem fockRegularizedLogPotential_continuous (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) {η : ℝ} (hη : 0 < η) :
    Continuous (fun z => fockRegularizedLogPotential S a η z) := by
  have he (z : ℂ) := fockRegularizedLogPotential_eq_activityDyson S hS a z hη
  simp_rw [he]
  exact regularizedDysonProfilePotential_continuous S a hS hη

end EllipticLaw.Section4
