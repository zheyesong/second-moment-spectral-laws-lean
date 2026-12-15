module

public import EllipticLaw.Section4.DysonProfileBlowup
public import EllipticLaw.Section4.FockBrownMeasureCharacterization

/-! # Exact operator-potential invariance under equally weighted site replication -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype β] [DecidableEq β] [Nonempty β]

theorem zeroHeightDysonPotential_profileBlowup (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential (profileBlowup S β) (fun i => q i.1) (profileBlowup_nonneg hS)
      (fun i => hq i.1) = (Fintype.card β : ℝ) * zeroHeightDysonPotential S q hS hq := by
  have he (t : ℝ) :
      logHeightDysonPotential (profileBlowup S β) (fun i => q i.1) (profileBlowup_nonneg hS)
        (fun i => (hq i.1).le) t = (Fintype.card β : ℝ) * logHeightDysonPotential S q hS (fun i => (hq i).le) t :=
    finiteDysonPotential_profileBlowup S q hS (fun i => (hq i).le) (Real.exp_pos (-t))
  unfold zeroHeightDysonPotential
  simp_rw [he]
  have hn : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ((OrderIso.mulLeft₀ (Fintype.card β : ℝ) hn).map_ciInf
    (logHeightDysonPotential_bddBelow S q hS hq)).symm

theorem dysonProfilePotential_profileBlowup (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    dysonProfilePotential (profileBlowup S β) (fun i => a i.1) (profileBlowup_nonneg hS) =
      dysonProfilePotential S a hS := by
  funext z
  have hiff : (∀ p : ι × β, 0 < diagonalActivity (fun i => a i.1) z p) ↔
      ∀ i : ι, 0 < diagonalActivity a z i := by
    constructor
    · intro h i
      exact h (i, Classical.choice (inferInstance : Nonempty β))
    · intro h p
      exact h p.1
  by_cases hz : ∀ i : ι, 0 < diagonalActivity a z i
  · rw [dysonProfilePotential_off_centers _ _ _ _ (hiff.mpr hz),
      dysonProfilePotential_off_centers _ _ _ _ hz]
    change zeroHeightDysonPotential (profileBlowup S β) (fun i => diagonalActivity a z i.1) _ _ / _ = _
    rw [zeroHeightDysonPotential_profileBlowup S (diagonalActivity a z) hS hz]
    simp only [Fintype.card_prod, Nat.cast_mul]
    have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · rw [dysonProfilePotential, dif_neg (fun h => hz (hiff.mp h)), dysonProfilePotential, dif_neg hz]

theorem fockRegularizedLogPotential_profileBlowup (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    fockRegularizedLogPotential (profileBlowup S β) (fun i => a i.1) η z =
      fockRegularizedLogPotential S a η z := by
  rw [fockRegularizedLogPotential_eq_activityDyson _ (profileBlowup_nonneg hS) _ z hη,
    fockRegularizedLogPotential_eq_activityDyson S hS a z hη]
  change finiteDysonPotential (profileBlowup S β) (fun i => diagonalActivity a z i.1) _ _ hη / _ = _
  rw [finiteDysonPotential_profileBlowup S (diagonalActivity a z) hS (diagonalActivity_nonneg a z) hη]
  simp only [Fintype.card_prod, Nat.cast_mul]
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem fockZeroHeightLogPotentialRepresentative_profileBlowup (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    fockZeroHeightLogPotentialRepresentative (profileBlowup S β) (fun i => a i.1) =
      fockZeroHeightLogPotentialRepresentative S a := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson _ (profileBlowup_nonneg hS) _,
    fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a, dysonProfilePotential_profileBlowup]

theorem IsFockBrownMeasure.profileBlowup {S : Profile ι} {a : ι → ℂ} {ν : ProbabilityMeasure ℂ}
    (hν : IsFockBrownMeasure S a ν) (hS : ∀ i j, 0 ≤ S i j) :
    IsFockBrownMeasure (profileBlowup S β) (fun i => a i.1) ν := by
  refine ⟨hν.logMoment, ?_⟩
  rw [fockZeroHeightLogPotentialRepresentative_profileBlowup S a hS]
  exact hν.potential

end EllipticLaw.Section4
