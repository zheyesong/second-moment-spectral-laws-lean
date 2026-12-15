module

public import EllipticLaw.Section4.ReplicatedProfileSequence

/-! # Diffuseness and logarithmic row tails of the full replicated sequence -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem replicatedProfileAt_entry_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (n : ℕ) (i j : Fin (n + 1)) :
    replicatedProfileAt S n i j ≤ (Fintype.card ι : ℝ) * dysonProfileMass S / (n + 1 : ℝ) := by
  unfold replicatedProfileAt
  split_ifs with h
  · letI : Nonempty (Fin (replicationMultiplicity ι n)) := ⟨⟨0, replicationMultiplicity_pos n h⟩⟩
    let e := replicationIndexEquiv ι n h
    have hb := profileBlowup_entry_le S hS (e.symm i) (e.symm j)
    have hc : (Fintype.card ι : ℝ) * (replicationMultiplicity ι n : ℝ) = (n + 1 : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' h : Fintype.card ι * ((n + 1) / Fintype.card ι) = n + 1)
    have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hk : (replicationMultiplicity ι n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (replicationMultiplicity_pos n h).ne'
    have he : dysonProfileMass S / (Fintype.card (Fin (replicationMultiplicity ι n)) : ℝ) =
        (Fintype.card ι : ℝ) * dysonProfileMass S / (n + 1 : ℝ) := by
      rw [Fintype.card_fin, ← hc]
      field_simp
    rw [he] at hb
    exact hb
  · change 0 ≤ (Fintype.card ι : ℝ) * dysonProfileMass S / (n + 1 : ℝ)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (dysonProfileMass_nonneg S hS)) (by positivity)

theorem replicatedProfileSequence_diffuse (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    VanishingMaxEntry (replicatedProfileSequence S hS) := by
  refine ⟨fun n => (Fintype.card ι : ℝ) * dysonProfileMass S / (n + 1 : ℝ),
    replicatedProfileAt_entry_bound S hS, ?_⟩
  simpa only [mul_zero, div_eq_mul_inv, one_mul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((Fintype.card ι : ℝ) * dysonProfileMass S)

theorem replicatedProfileSequence_row_tails (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    HasLogarithmicRowTails (replicatedProfileSequence S hS) := by
  apply bounded_average_variance_implies_row_tails _ (dysonProfileMass_nonneg S hS)
  intro n
  change (∑ i : Fin (n + 1), rowVarianceSum (replicatedProfileAt S n) i) ≤ dysonProfileMass S * (n + 1 : ℝ)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => replicatedProfileAt_row_bound S hS n i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm] using h

theorem replicatedProfileSequence_bounded_log_rows (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    HasBoundedLogRowAverage (replicatedProfileSequence S hS) :=
  row_tails_imply_bounded_log_row_average _ (replicatedProfileSequence_row_tails S hS)

theorem replicatedDiagonalAt_meanSquare_bdd (a : ι → ℂ) :
    BddAbove (Set.range (fun n => diagonalMeanSquare (replicatedDiagonalAt a n))) := by
  refine ⟨diagonalMeanSquare a, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact replicatedDiagonalAt_meanSquare_bound a n

end EllipticLaw.Section4
