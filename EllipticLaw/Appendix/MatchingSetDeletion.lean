module

public import EllipticLaw.Appendix.MatchingRootBounds

/-!
# Appendix A.1-A.2: deleting a finite vertex set

The one-vertex matching bound iterates with one common positive constant.
Squaring gives the coefficient estimate used in cycle inclusion probabilities.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

theorem finite_deletion_iterate {ι : Type*} [DecidableEq ι]
    (F : Finset ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hdel : ∀ J : Finset ι, ∀ i ∈ J, c * F (J.erase i) ≤ F J)
    (K J : Finset ι) (hK : K ⊆ J) : c ^ K.card * F (J \ K) ≤ F J := by
  induction K using Finset.induction_on generalizing J with
  | empty => simp
  | @insert i K hi ih =>
    have hiJ : i ∈ J := hK (Finset.mem_insert_self _ _)
    have hKJ : K ⊆ J.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), hK (Finset.mem_insert_of_mem hj)⟩
    have hdiff : J \ insert i K = (J.erase i) \ K := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    calc
      _ = c * (c ^ K.card * F ((J.erase i) \ K)) := by
        rw [Finset.card_insert_of_notMem hi, hdiff, pow_succ]
        ring
      _ ≤ c * F (J.erase i) := mul_le_mul_of_nonneg_left (ih (J.erase i) hKJ) hc
      _ ≤ F J := hdel J i hiJ

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem matching_set_deletion_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (K J : Finset ι) (hK : K ⊆ J) :
    matchingDeletionScale ρ z ^ K.card * ‖matchingValue S (ρ : ℂ) (J \ K) z‖ ≤
      ‖matchingValue S (ρ : ℂ) J z‖ :=
  finite_deletion_iterate (fun J => ‖matchingValue S (ρ : ℂ) J z‖)
    (matchingDeletionScale_pos ρ hz).le (matching_deletion_bound S hS hsym hrow ρ hρ hz) K J hK

theorem matching_set_deletion_square_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∉ focalSegment ρ)
    (K J : Finset ι) (hK : K ⊆ J) :
    matchingDeletionScale ρ z ^ (2 * K.card) * ‖matchingValue S (ρ : ℂ) (J \ K) z‖ ^ 2 ≤
      ‖matchingValue S (ρ : ℂ) J z‖ ^ 2 := by
  have h := matching_set_deletion_bound S hS hsym hrow ρ hρ hz K J hK
  have hs := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg (matchingDeletionScale_pos ρ hz).le _) (norm_nonneg _)) h 2
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using hs

end EllipticLaw
