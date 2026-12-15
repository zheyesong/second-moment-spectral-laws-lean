module

public import EllipticLaw.Section4.FiniteProfileReindex

/-! # Relabeling preserves permanent pressure and actual operator potentials -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rowVarianceSum_profileReindex (e : ι ≃ κ) (S : Profile ι) (i : κ) :
    rowVarianceSum (profileReindex e S) i = rowVarianceSum S (e.symm i) :=
  e.symm.sum_comp (fun j => S (e.symm i) j)

theorem activityMatrix_profileReindex (e : ι ≃ κ) (S : Profile ι) (q : ι → ℝ) :
    activityMatrix (profileReindex e S) (fun i => q (e.symm i)) = profileReindex e (activityMatrix S q) := by
  ext i j
  simp [profileReindex, activityMatrix, Matrix.diagonal_apply, e.symm.injective.eq_iff]

theorem permanentPressure_profileReindex (e : ι ≃ κ) (S : Profile ι) (a : ι → ℂ) (z : ℂ) :
    permanentPressure (profileReindex e S) (fun i => a (e.symm i)) z = permanentPressure S a z := by
  unfold permanentPressure
  change Real.log (Matrix.permanent (activityMatrix (profileReindex e S)
    (fun i => diagonalActivity a z (e.symm i)))) / (2 * Fintype.card κ) = _
  rw [activityMatrix_profileReindex]
  change Real.log (Matrix.permanent (Matrix.of fun i j : κ =>
    activityMatrix S (diagonalActivity a z) (e.symm i) (e.symm j))) / (2 * Fintype.card κ) = _
  rw [permanent_reindex_equiv, ← Fintype.card_congr e]

theorem diagonalMeanSquare_profileReindex (e : ι ≃ κ) (a : ι → ℂ) :
    diagonalMeanSquare (fun i => a (e.symm i)) = diagonalMeanSquare a := by
  unfold diagonalMeanSquare
  rw [e.symm.sum_comp (fun i => ‖a i‖^2), ← Fintype.card_congr e]

theorem averageLogRows_profileReindex (e : ι ≃ κ) (S : Profile ι) (r : ℝ) :
    averageLogRows (profileReindex e S) r = averageLogRows S r := by
  unfold averageLogRows
  simp only [rowVarianceSum_profileReindex]
  rw [e.symm.sum_comp (fun i => Real.log (1 + rowVarianceSum S i / r^2)), ← Fintype.card_congr e]

theorem zeroHeightDysonPotential_profileReindex (e : ι ≃ κ) (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential (profileReindex e S) (fun i => q (e.symm i)) (profileReindex_nonneg e hS)
      (fun i => hq _) = zeroHeightDysonPotential S q hS hq := by
  have he (t : ℝ) : logHeightDysonPotential (profileReindex e S) (fun i => q (e.symm i))
      (profileReindex_nonneg e hS) (fun i => (hq _).le) t =
      logHeightDysonPotential S q hS (fun i => (hq i).le) t :=
    finiteDysonPotential_profileReindex e S q hS (fun i => (hq i).le) (Real.exp_pos (-t))
  unfold zeroHeightDysonPotential
  simp_rw [he]

variable [Nonempty ι] [Nonempty κ]

theorem dysonProfilePotential_profileReindex (e : ι ≃ κ) (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    dysonProfilePotential (profileReindex e S) (fun i => a (e.symm i)) (profileReindex_nonneg e hS) =
      dysonProfilePotential S a hS := by
  funext z
  have hiff : (∀ j : κ, 0 < diagonalActivity (fun i => a (e.symm i)) z j) ↔
      ∀ i : ι, 0 < diagonalActivity a z i := by
    constructor
    · intro h i
      simpa only [diagonalActivity, Equiv.symm_apply_apply] using h (e i)
    · intro h j
      exact h (e.symm j)
  by_cases hz : ∀ i, 0 < diagonalActivity a z i
  · rw [dysonProfilePotential_off_centers _ _ _ _ (hiff.mpr hz), dysonProfilePotential_off_centers _ _ _ _ hz]
    change zeroHeightDysonPotential (profileReindex e S) (fun i => diagonalActivity a z (e.symm i)) _ _ / _ = _
    rw [zeroHeightDysonPotential_profileReindex e S (diagonalActivity a z) hS hz, ← Fintype.card_congr e]
  · rw [dysonProfilePotential, dif_neg (fun h => hz (hiff.mp h)), dysonProfilePotential, dif_neg hz]

theorem fockZeroHeightLogPotentialRepresentative_profileReindex (e : ι ≃ κ) (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    fockZeroHeightLogPotentialRepresentative (profileReindex e S) (fun i => a (e.symm i)) =
      fockZeroHeightLogPotentialRepresentative S a := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson _ (profileReindex_nonneg e hS) _,
    fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a, dysonProfilePotential_profileReindex]

end EllipticLaw.Section4
