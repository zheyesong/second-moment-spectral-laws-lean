module

public import EllipticLaw.Section4.ProfileReindexPotentials

/-! # A diffuse sequence containing exact replicas of any fixed finite profile

At sizes divisible by the original cardinality this uses equal site replication.
At all other sizes it uses the zero profile. The divisible sizes are cofinal.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def replicationMultiplicity (ι : Type*) [Fintype ι] (n : ℕ) : ℕ := (n + 1) / Fintype.card ι

def replicationIndexEquiv (ι : Type*) [Fintype ι] (n : ℕ) (h : Fintype.card ι ∣ n + 1) :
    (ι × Fin (replicationMultiplicity ι n)) ≃ Fin (n + 1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_div_cancel' h)

theorem replicationMultiplicity_pos (n : ℕ) (h : Fintype.card ι ∣ n + 1) :
    0 < replicationMultiplicity ι n := by
  have he : Fintype.card ι * replicationMultiplicity ι n = n + 1 := Nat.mul_div_cancel' h
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, Nat.mul_zero] at he
  omega

def replicatedProfileAt (S : Profile ι) (n : ℕ) : Profile (Fin (n + 1)) :=
  if h : Fintype.card ι ∣ n + 1 then
    profileReindex (replicationIndexEquiv ι n h) (profileBlowup S (Fin (replicationMultiplicity ι n))) else 0

def replicatedDiagonalAt (a : ι → ℂ) (n : ℕ) : Fin (n + 1) → ℂ :=
  if h : Fintype.card ι ∣ n + 1 then
    fun i => a (((replicationIndexEquiv ι n h).symm i).1) else fun _ => 0

theorem replicatedProfileAt_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (n : ℕ) :
    ∀ i j, 0 ≤ replicatedProfileAt S n i j := by
  intro i j
  unfold replicatedProfileAt
  split_ifs with h
  · letI : Nonempty (Fin (replicationMultiplicity ι n)) := ⟨⟨0, replicationMultiplicity_pos n h⟩⟩
    exact profileReindex_nonneg _ (profileBlowup_nonneg hS) i j
  · exact le_rfl

def replicatedProfileSequence (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) : GeneralProfileSequence where
  S := replicatedProfileAt S
  nonneg := replicatedProfileAt_nonneg S hS

theorem replicatedProfileAt_row_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (n : ℕ) (i : Fin (n + 1)) :
    rowVarianceSum (replicatedProfileAt S n) i ≤ dysonProfileMass S := by
  unfold replicatedProfileAt
  split_ifs with h
  · letI : Nonempty (Fin (replicationMultiplicity ι n)) := ⟨⟨0, replicationMultiplicity_pos n h⟩⟩
    rw [rowVarianceSum_profileReindex, rowVarianceSum_profileBlowup]
    exact dysonProfileMass_row S hS _
  · simpa only [rowVarianceSum, Matrix.zero_apply, Finset.sum_const_zero] using dysonProfileMass_nonneg S hS

theorem replicatedDiagonalAt_meanSquare_bound (a : ι → ℂ) (n : ℕ) :
    diagonalMeanSquare (replicatedDiagonalAt a n) ≤ diagonalMeanSquare a := by
  unfold replicatedDiagonalAt
  split_ifs with h
  · letI : Nonempty (Fin (replicationMultiplicity ι n)) := ⟨⟨0, replicationMultiplicity_pos n h⟩⟩
    rw [diagonalMeanSquare_profileReindex (replicationIndexEquiv ι n h)
      (fun p : ι × Fin (replicationMultiplicity ι n) => a p.1), diagonalMeanSquare_profileBlowup]
  · simp only [diagonalMeanSquare, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, zero_div]
    exact div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg ‖a i‖)) (Nat.cast_nonneg _)

theorem replicatedProfileAt_fockPotential (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (n : ℕ) (h : Fintype.card ι ∣ n + 1) :
    fockZeroHeightLogPotentialRepresentative (replicatedProfileAt S n) (replicatedDiagonalAt a n) =
      fockZeroHeightLogPotentialRepresentative S a := by
  letI : Nonempty (Fin (replicationMultiplicity ι n)) := ⟨⟨0, replicationMultiplicity_pos n h⟩⟩
  rw [replicatedProfileAt, dif_pos h, replicatedDiagonalAt, dif_pos h,
    fockZeroHeightLogPotentialRepresentative_profileReindex (replicationIndexEquiv ι n h)
      (profileBlowup S (Fin (replicationMultiplicity ι n)))
      (fun p : ι × Fin (replicationMultiplicity ι n) => a p.1) (profileBlowup_nonneg hS),
    fockZeroHeightLogPotentialRepresentative_profileBlowup S a hS]

def replicationSubsequence (ι : Type*) [Fintype ι] (n : ℕ) : ℕ := Fintype.card ι * (n + 1) - 1

theorem replicationSubsequence_ge (n : ℕ) : n ≤ replicationSubsequence ι n := by
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hm := Nat.mul_le_mul_right (n + 1) hN
  simp only [one_mul] at hm
  unfold replicationSubsequence
  omega

theorem replicationSubsequence_divisible (n : ℕ) : Fintype.card ι ∣ replicationSubsequence ι n + 1 := by
  have hp : 1 ≤ Fintype.card ι * (n + 1) := Nat.mul_pos Fintype.card_pos (Nat.succ_pos n)
  simp only [replicationSubsequence, Nat.sub_add_cancel hp]
  exact Nat.dvd_mul_right _ _

theorem replicationSubsequence_tendsto : Tendsto (replicationSubsequence ι) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (replicationSubsequence_ge n)

end EllipticLaw.Section4
