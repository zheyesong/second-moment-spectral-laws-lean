module

public import EllipticLaw.Appendix.ProfileErrorEnvelope
public import EllipticLaw.Appendix.MatchingCavityMoments

/-! # Row deviations after deleting finitely many vertices

A largest-entry bound controls the lost row mass. The deviation is propagated
by the nonnegative profile envelope in the cavity-moment comparison.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def profileRowDeviation (S : Profile ι) (ρ b : ℝ) (i : ι) : ℝ :=
  |ρ * (∑ j, S i j) - b|

def matchingMomentRowError (S : Profile ι) (ρ b ε : ℝ) (L : ℕ) (i : ι) : ℝ :=
  profileRowDeviation S ρ b i + L * ε

omit [LinearOrder ι] in
theorem matchingMomentRowError_nonneg (S : Profile ι) (ρ b : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (L : ℕ) (i : ι) : 0 ≤ matchingMomentRowError S ρ b ε L i := by
  exact add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε)

theorem profile_deleted_row_mass_le (S : Profile ι) {ε : ℝ} (hbound : ∀ i j, S i j ≤ ε)
    (K : Finset ι) (i : ι) : (∑ j ∈ Kᶜ, S i j) ≤ (Kᶜ.card : ℝ) * ε := by
  calc
    _ ≤ ∑ _j ∈ Kᶜ, ε := Finset.sum_le_sum (fun j hj => hbound i j)
    _ = _ := by simp

theorem profile_deleted_row_deviation_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hbound : ∀ i j, S i j ≤ ε)
    (K : Finset ι) (i : ι) :
    |ρ * (∑ j ∈ K, S i j) - b| ≤ profileRowDeviation S ρ b i + (Kᶜ.card : ℝ) * ε := by
  have hs := Finset.sum_add_sum_compl K (fun j => S i j)
  have hnonneg : 0 ≤ ∑ j ∈ Kᶜ, S i j := Finset.sum_nonneg (fun j hj => hS i j)
  have he : ρ * (∑ j ∈ K, S i j) - b =
      (ρ * (∑ j, S i j) - b) - ρ * (∑ j ∈ Kᶜ, S i j) := by
    rw [← hs]
    ring
  rw [he]
  calc
    _ ≤ |ρ * (∑ j, S i j) - b| + |ρ * (∑ j ∈ Kᶜ, S i j)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (ρ * (∑ j, S i j) - b) (ρ * (∑ j ∈ Kᶜ, S i j))
    _ = profileRowDeviation S ρ b i + ρ * (∑ j ∈ Kᶜ, S i j) := by
      rw [abs_mul, abs_of_nonneg hρ, abs_of_nonneg hnonneg]
      rfl
    _ ≤ profileRowDeviation S ρ b i + (∑ j ∈ Kᶜ, S i j) := by
      gcongr
      exact mul_le_of_le_one_left hnonneg hρ1
    _ ≤ _ := by gcongr; exact profile_deleted_row_mass_le S hbound K i

theorem profile_deleted_row_deviation_budget (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε)
    (hbound : ∀ i j, S i j ≤ ε) (K : Finset ι) (i : ι) (L : ℕ) (hL : Kᶜ.card ≤ L) :
    |ρ * (∑ j ∈ K, S i j) - b| ≤ matchingMomentRowError S ρ b ε L i := by
  apply (profile_deleted_row_deviation_le S hS hρ hρ1 hbound K i).trans
  unfold matchingMomentRowError
  gcongr

theorem card_compl_erase_of_mem (J : Finset ι) {i : ι} (hi : i ∈ J) :
    (J.erase i)ᶜ.card = Jᶜ.card + 1 := by
  rw [Finset.card_compl, Finset.card_compl, Finset.card_erase_of_mem hi]
  have hb : J.card ≤ Fintype.card ι := Finset.card_le_univ J
  have hp : 0 < J.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem abs_mul_sub_mul_le_nonneg (A B a b : ℝ) (hB : 0 ≤ B) (ha : 0 ≤ a) :
    |A * B - a * b| ≤ B * |A - a| + a * |B - b| := by
  have he : A * B - a * b = (A - a) * B + a * (B - b) := by ring
  rw [he]
  calc
    _ ≤ |(A - a) * B| + |a * (B - b)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg ha]; ring

omit [Fintype ι] [LinearOrder ι] in
theorem abs_scaled_weighted_sum_sub (K : Finset ι) (w f : ι → ℝ)
    (hw : ∀ j ∈ K, 0 ≤ w j) {ρ b t : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t) :
    |ρ * (∑ j ∈ K, w j * f j) - b * t| ≤
      (∑ j ∈ K, w j * |f j - t|) + |ρ * (∑ j ∈ K, w j) - b| * t := by
  have he : ρ * (∑ j ∈ K, w j * f j) - b * t =
      ρ * (∑ j ∈ K, w j * (f j - t)) + (ρ * (∑ j ∈ K, w j) - b) * t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hs : |∑ j ∈ K, w j * (f j - t)| ≤ ∑ j ∈ K, w j * |f j - t| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    apply Finset.sum_congr rfl
    intro j hj
    rw [abs_mul, abs_of_nonneg (hw j hj)]
  have hd : 0 ≤ ∑ j ∈ K, w j * |f j - t| :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (abs_nonneg _))
  rw [he]
  calc
    _ ≤ |ρ * (∑ j ∈ K, w j * (f j - t))| + |(ρ * (∑ j ∈ K, w j) - b) * t| := abs_add_le _ _
    _ = ρ * |∑ j ∈ K, w j * (f j - t)| + |ρ * (∑ j ∈ K, w j) - b| * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg ht]
    _ ≤ ρ * (∑ j ∈ K, w j * |f j - t|) + |ρ * (∑ j ∈ K, w j) - b| * t := by gcongr
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_left hd hρ1

omit [LinearOrder ι] in
theorem abs_scaled_cavity_product_sub (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, ∑ j, S i j ≤ 1) (K : Finset ι) (i : ι) (f : ι → ℝ)
    {ρ b A a t C D : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ j ∈ K, 0 ≤ f j) (hfD : ∀ j ∈ K, f j ≤ D)
    (ha : 0 ≤ a) (haC : a ≤ C) (ht : 0 ≤ t) (htD : t ≤ D) :
    |ρ * A * (∑ j ∈ K, S i j * f j) - b * a * t| ≤
      D * |A - a| + C * (∑ j ∈ K, S i j * |f j - t|) +
        C * D * |ρ * (∑ j ∈ K, S i j) - b| := by
  have hD : 0 ≤ D := ht.trans htD
  have hC : 0 ≤ C := ha.trans haC
  have hsum0 : 0 ≤ ∑ j ∈ K, S i j * f j :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hS i j) (hf j hj))
  have hsumD : (∑ j ∈ K, S i j * f j) ≤ D := by
    calc
      _ ≤ ∑ j ∈ K, S i j * D := Finset.sum_le_sum
        (fun j hj => mul_le_mul_of_nonneg_left (hfD j hj) (hS i j))
      _ = (∑ j ∈ K, S i j) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ D := by simpa only [one_mul] using!
        mul_le_mul_of_nonneg_right (profile_subsum_le_one S hS hrow i K) hD
  have hg0 : 0 ≤ ρ * (∑ j ∈ K, S i j * f j) := mul_nonneg hρ hsum0
  have hgD : ρ * (∑ j ∈ K, S i j * f j) ≤ D :=
    (mul_le_of_le_one_left hsum0 hρ1).trans hsumD
  have hi := abs_scaled_weighted_sum_sub K (fun j => S i j) f (fun j hj => hS i j) (b := b) hρ hρ1 ht
  have hiD : |ρ * (∑ j ∈ K, S i j * f j) - b * t| ≤
      (∑ j ∈ K, S i j * |f j - t|) + |ρ * (∑ j ∈ K, S i j) - b| * D := by
    apply hi.trans
    gcongr
  have he : ρ * A * (∑ j ∈ K, S i j * f j) - b * a * t =
      A * (ρ * (∑ j ∈ K, S i j * f j)) - a * (b * t) := by ring
  rw [he]
  calc
    _ ≤ (ρ * (∑ j ∈ K, S i j * f j)) * |A - a| +
        a * |ρ * (∑ j ∈ K, S i j * f j) - b * t| :=
      abs_mul_sub_mul_le_nonneg _ _ _ _ hg0 ha
    _ ≤ D * |A - a| + C * ((∑ j ∈ K, S i j * |f j - t|) +
        |ρ * (∑ j ∈ K, S i j) - b| * D) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hgD (abs_nonneg _)
      · exact mul_le_mul haC hiD (abs_nonneg _) hC
    _ = _ := by ring

end EllipticLaw
