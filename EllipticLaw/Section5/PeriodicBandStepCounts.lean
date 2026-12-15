module

public import EllipticLaw.PeriodicBandProfiles
public import Mathlib.Data.Fin.Basic

/-! # Exact finite cycle-band support and the denominator 2W+1 -/

@[expose] public section
noncomputable section
open scoped Fin.NatCast
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def cyclicStepDistance (n : ℕ) (x : Fin (n + 1)) : ℕ := min x.val (-x).val

theorem cyclicStepDistance_neg (n : ℕ) (x : Fin (n + 1)) :
    cyclicStepDistance n (-x) = cyclicStepDistance n x := by
  simp only [cyclicStepDistance, neg_neg, min_comm]

theorem positive_cycle_steps_mem (n r : ℕ) (hr : r ≤ n + 1) (x : Fin (n + 1)) :
    x ∈ (Finset.range r).image (fun k : ℕ => (k : Fin (n + 1))) ↔ x.val < r := by
  constructor
  · rintro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkN : k < n + 1 := (Finset.mem_range.mp hk).trans_le hr
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hkN] using Finset.mem_range.mp hk
  · intro hx
    exact Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr hx, by simp⟩

theorem periodicBandSupport_eq_distance (n W : ℕ) (hW : W < n + 1) (x : Fin (n + 1)) :
    x ∈ periodicBandSupport n (W + 1) ↔ cyclicStepDistance n x ≤ W := by
  have hr : W + 1 ≤ n + 1 := by omega
  change x ∈ _ ∪ _ ↔ _
  rw [Finset.mem_union, positive_cycle_steps_mem n (W + 1) hr]
  have hNeg : x ∈ ((Finset.range (W + 1)).image (fun k : ℕ => (k : Fin (n + 1)))).image
      (fun y => -y) ↔ (-x).val < W + 1 := by
    constructor
    · rintro hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hx
      have hxy : y = -x := by rw [← heq, neg_neg]
      rw [hxy] at hy
      exact (positive_cycle_steps_mem n (W + 1) hr (-x)).mp hy
    · intro hx
      exact Finset.mem_image.mpr ⟨-x, (positive_cycle_steps_mem n (W + 1) hr (-x)).mpr hx, neg_neg x⟩
  rw [hNeg]
  simp only [cyclicStepDistance, min_le_iff]
  omega

theorem periodicBandSupport_card_sharp_upper (n W : ℕ) :
    (periodicBandSupport n (W + 1)).card ≤ 2 * W + 1 := by
  let A := (Finset.range (W + 1)).image (fun k : ℕ => (k : Fin (n + 1)))
  have hZero : (0 : Fin (n + 1)) ∈ A := Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  have hInter : 1 ≤ (A ∩ A.image (fun x => -x)).card := by
    apply Finset.one_le_card.mpr
    exact ⟨0, Finset.mem_inter.mpr ⟨hZero, Finset.mem_image.mpr ⟨0, hZero, by simp⟩⟩⟩
  have hA : A.card ≤ W + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hNeg : (A.image (fun x => -x)).card ≤ A.card := Finset.card_image_le
  have hUnion := Finset.card_union_add_card_inter A (A.image (fun x => -x))
  change (A ∪ A.image (fun x => -x)).card ≤ _
  omega

theorem periodicBandSupport_card_exact (n W : ℕ) (hW : 2 * W < n + 1) :
    (periodicBandSupport n (W + 1)).card = 2 * W + 1 := by
  let A := (Finset.range (W + 1)).image (fun k : ℕ => (k : Fin (n + 1)))
  have hCard : A.card = W + 1 := by
    have hInj : Set.InjOn (fun k : ℕ => (k : Fin (n + 1))) (Finset.range (W + 1)) := by
      intro k hk l hl hkl
      have hkN : k < n + 1 := by have := Finset.mem_range.mp hk; omega
      have hlN : l < n + 1 := by have := Finset.mem_range.mp hl; omega
      have h := congrArg Fin.val hkl
      simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hkN, Nat.mod_eq_of_lt hlN] using h
    exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range _)
  have hNegCard : (A.image (fun x => -x)).card = A.card := Finset.card_image_of_injective _ neg_injective
  have hInter : A ∩ A.image (fun x => -x) = {0} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      obtain ⟨l, hl, hly⟩ := Finset.mem_image.mp hy
      have hSum : ((k + l : ℕ) : Fin (n + 1)) = 0 := by
        rw [Nat.cast_add, hkx, hly, ← hyx]
        simp
      have hkW := Finset.mem_range.mp hk
      have hlW := Finset.mem_range.mp hl
      have hSmall : k + l < n + 1 := by omega
      have hz := congrArg Fin.val hSum
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt hSmall, Fin.val_zero] at hz
      have hk0 : k = 0 := by omega
      simp only [Finset.mem_singleton]
      rw [← hkx, hk0]
      simp
    · intro hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst x
      have hZero : (0 : Fin (n + 1)) ∈ A := Finset.mem_image.mpr ⟨0, by simp, by simp⟩
      exact Finset.mem_inter.mpr ⟨hZero, Finset.mem_image.mpr ⟨0, hZero, by simp⟩⟩
  have hUnion := Finset.card_union_add_card_inter A (A.image (fun x => -x))
  rw [hInter, Finset.card_singleton, hCard, hNegCard, hCard] at hUnion
  change (A ∪ A.image (fun x => -x)).card = _
  omega

end EllipticLaw.Section5
