module

public import EllipticLaw.ProfileConstructions
public import Mathlib.Data.Nat.Sqrt

/-! # Periodic band profiles with arbitrary diverging bandwidth

The allowed steps are `0,...,r-1` and their negatives modulo the matrix size.
Their number lies between r and 2r when r is at most the size. Consequently the
largest variance is at most 1/r, with no further rate condition on r.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology Fin.NatCast

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def periodicBandSupport (n r : ℕ) : Finset (Fin (n+1)) :=
  let A := (Finset.range r).image (fun k : ℕ => (k:Fin (n+1)))
  A ∪ A.image (fun x => -x)

theorem periodicBandSupport_nonempty (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (periodicBandSupport n r).Nonempty := by
  refine ⟨0,Finset.mem_union_left _ ?_⟩
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hr,by simp⟩

theorem periodicBandSupport_neg (n r : ℕ) (x : Fin (n+1)) :
    (-x∈periodicBandSupport n r ↔ x∈periodicBandSupport n r) := by
  have hclosed (y : Fin (n+1)) (hy : y∈periodicBandSupport n r) : -y∈periodicBandSupport n r := by
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,h,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (by simpa only [neg_neg] using hz)
  exact ⟨fun h => by simpa only [neg_neg] using hclosed (-x) h,hclosed x⟩

theorem periodicBandSupport_card_lower (n : ℕ) {r : ℕ} (hr : r ≤ n+1) :
    r ≤ (periodicBandSupport n r).card := by
  let f : ℕ → Fin (n+1) := fun k => (k:Fin (n+1))
  have hf : Set.InjOn f (Finset.range r) := by
    intro a ha b hb hab
    have haN : a < n+1 := (Finset.mem_range.mp ha).trans_le hr
    have hbN : b < n+1 := (Finset.mem_range.mp hb).trans_le hr
    have hh := congrArg (fun v : Fin (n+1) => v.val) hab
    simpa only [f,Fin.val_natCast,Nat.mod_eq_of_lt haN,Nat.mod_eq_of_lt hbN] using hh
  have hc : ((Finset.range r).image f).card=r := by
    rw [Finset.card_image_of_injOn hf,Finset.card_range]
  calc
    r = ((Finset.range r).image f).card := hc.symm
    _ ≤ (periodicBandSupport n r).card := Finset.card_le_card Finset.subset_union_left

theorem periodicBandSupport_card_upper (n r : ℕ) : (periodicBandSupport n r).card ≤ 2*r := by
  let A := (Finset.range r).image (fun k : ℕ => (k:Fin (n+1)))
  have hA : A.card ≤ r := Finset.card_image_le.trans_eq (Finset.card_range r)
  change (A ∪ A.image (fun x => -x)).card ≤ 2*r
  calc
    _ ≤ A.card+(A.image (fun x => -x)).card := Finset.card_union_le A (A.image (fun x => -x))
    _ ≤ A.card+A.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ r+r := Nat.add_le_add hA hA
    _ = 2*r := by omega

def periodicBandProfileSequence (r : ℕ → ℕ)
    (hr : ∀ n, 0 < r n) (hrN : ∀ n, r n ≤ n+1) (hr_tendsto : Tendsto r atTop atTop) : ProfileSequence :=
  symmetricStepProfileSequence (fun n => periodicBandSupport n (r n))
    (fun n => periodicBandSupport_nonempty n (hr n))
    (fun n => periodicBandSupport_neg n (r n)) (fun n => 1/(r n:ℝ))
    (fun n => one_div_le_one_div_of_le (by exact_mod_cast hr n)
      (by exact_mod_cast periodicBandSupport_card_lower n (hrN n)))
    (by simpa only [Function.comp_def] using!
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr_tendsto)

theorem periodicBandProfileSequence_apply (r : ℕ → ℕ)
    (hr : ∀ n, 0 < r n) (hrN : ∀ n, r n ≤ n+1) (hr_tendsto : Tendsto r atTop atTop)
    (n : ℕ) (i j : Fin (n+1)) :
    (periodicBandProfileSequence r hr hrN hr_tendsto).S n i j=
      if j-i∈periodicBandSupport n (r n) then 1/((periodicBandSupport n (r n)).card:ℝ) else 0 := rfl

theorem periodicBandProfileSequence_entry_le (r : ℕ → ℕ)
    (hr : ∀ n, 0 < r n) (hrN : ∀ n, r n ≤ n+1) (hr_tendsto : Tendsto r atTop atTop)
    (n : ℕ) (i j : Fin (n+1)) : (periodicBandProfileSequence r hr hrN hr_tendsto).S n i j ≤ 1/(r n:ℝ) :=
  (periodicBandProfileSequence r hr hrN hr_tendsto).entry_le n i j

def clippedBandwidth (r : ℕ → ℕ) (n : ℕ) : ℕ := min (n+1) (max 1 (r n))

theorem clippedBandwidth_pos (r : ℕ → ℕ) (n : ℕ) : 0 < clippedBandwidth r n := by
  unfold clippedBandwidth
  omega

theorem clippedBandwidth_le_size (r : ℕ → ℕ) (n : ℕ) : clippedBandwidth r n ≤ n+1 := min_le_left _ _

theorem clippedBandwidth_tendsto (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) :
    Tendsto (clippedBandwidth r) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b,(tendsto_atTop.1 hr) b] with n hn hrn
  change b ≤ min (n+1) (max 1 (r n))
  exact le_min (by omega) (hrn.trans (le_max_right _ _))

def arbitraryPeriodicBandProfileSequence (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) : ProfileSequence :=
  periodicBandProfileSequence (clippedBandwidth r) (clippedBandwidth_pos r)
    (clippedBandwidth_le_size r) (clippedBandwidth_tendsto r hr)

theorem arbitraryPeriodicBandProfileSequence_apply_of_bounds
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (n : ℕ) (hn : 0 < r n) (hN : r n ≤ n+1)
    (i j : Fin (n+1)) :
    (arbitraryPeriodicBandProfileSequence r hr).S n i j=
      if j-i∈periodicBandSupport n (r n) then 1/((periodicBandSupport n (r n)).card:ℝ) else 0 := by
  change (if j-i∈periodicBandSupport n (min (n+1) (max 1 (r n))) then
    1/((periodicBandSupport n (min (n+1) (max 1 (r n)))).card:ℝ) else 0)= _
  rw [max_eq_right (by omega : 1 ≤ r n),min_eq_right hN]

theorem sqrtBandwidth_pos (n : ℕ) : 0 < Nat.sqrt (n+1) := by
  have hh : 1 ≤ Nat.sqrt (n+1) := Nat.le_sqrt.mpr (by omega)
  omega

theorem sqrtBandwidth_tendsto : Tendsto (fun n : ℕ => Nat.sqrt (n+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact Nat.le_sqrt.mpr (by omega)

def sqrtBandProfileSequence : ProfileSequence :=
  periodicBandProfileSequence (fun n => Nat.sqrt (n+1)) sqrtBandwidth_pos
    (fun n => Nat.sqrt_le_self (n+1)) sqrtBandwidth_tendsto

end EllipticLaw
