module

public import EllipticLaw.Appendix.CycleInsertion
public import EllipticLaw.Appendix.MatrixWalkExpansion

/-! # Encoding a cycle as a closed walk -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

theorem cycle_isCycleOn_support {c : Equiv.Perm ι} (hc : c.IsCycle) :
    c.IsCycleOn (c.support : Set ι) := by
  convert hc.isCycleOn using 1
  ext x
  simp

def cycleOrbitEquiv {c : Equiv.Perm ι} (hc : c.IsCycle) (a : ι) (ha : a ∈ c.support) :
    Fin c.support.card ≃ c.support :=
  Equiv.ofBijective
    (fun t => ⟨(c ^ t.val) a, Equiv.Perm.pow_apply_mem_support.mpr ha⟩)
    ⟨fun t u h => Fin.ext ((cycle_isCycleOn_support hc).injOn_pow_apply ha
        t.isLt u.isLt (congrArg Subtype.val h)),
      fun b => by
        obtain ⟨m, hm, he⟩ := (cycle_isCycleOn_support hc).exists_pow_eq ha b.property
        exact ⟨⟨m, hm⟩, Subtype.ext he⟩⟩

def rootedCycleWord (c : Equiv.Perm ι) (a : ι) (n : ℕ) : Fin (n + 1) → ι :=
  fun t => (c ^ t.val) a

def cyclicSuccessor {n : ℕ} (t : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(t.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem cycle_apply_rootedWord {c : Equiv.Perm ι} (hc : c.IsCycle) (a : ι) {n : ℕ}
    (hcard : c.support.card = n + 1) (t : Fin (n + 1)) :
    c (rootedCycleWord c a n t) = rootedCycleWord c a n (cyclicSuccessor t) := by
  change c ((c ^ t.val) a) = (c ^ ((t.val + 1) % (n + 1))) a
  have hmod := pow_mod_orderOf c (t.val + 1)
  rw [hc.orderOf, hcard] at hmod
  rw [hmod, pow_succ']
  rfl

theorem rootedCycleWord_mem_support {c : Equiv.Perm ι} (a : ι) (ha : a ∈ c.support)
    (n : ℕ) (t : Fin (n + 1)) : rootedCycleWord c a n t ∈ c.support :=
  Equiv.Perm.pow_apply_mem_support.mpr ha

theorem exists_rootedCycleWord {c : Equiv.Perm ι} (hc : c.IsCycle) (a : ι)
    (ha : a ∈ c.support) {n : ℕ} (hcard : c.support.card = n + 1)
    (i : ι) (hi : i ∈ c.support) : ∃ t : Fin (n + 1), rootedCycleWord c a n t = i := by
  obtain ⟨m, hm, he⟩ := (cycle_isCycleOn_support hc).exists_pow_eq ha hi
  exact ⟨⟨m, hcard ▸ hm⟩, he⟩

theorem rootedCycleWord_determines_cycle {c d : Equiv.Perm ι}
    (hc : c.IsCycle) (hd : d.IsCycle) (a b : ι)
    (ha : a ∈ c.support) (hb : b ∈ d.support) {n : ℕ}
    (hcardc : c.support.card = n + 1) (hcardd : d.support.card = n + 1)
    (hword : rootedCycleWord c a n = rootedCycleWord d b n) : c = d := by
  have hs : c.support = d.support := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      obtain ⟨t, rfl⟩ := exists_rootedCycleWord hc a ha hcardc i hi
      rw [hword]
      exact rootedCycleWord_mem_support b hb n t
    · intro hi
      obtain ⟨t, rfl⟩ := exists_rootedCycleWord hd b hb hcardd i hi
      rw [← hword]
      exact rootedCycleWord_mem_support a ha n t
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ c.support
  · obtain ⟨t, rfl⟩ := exists_rootedCycleWord hc a ha hcardc i hi
    rw [cycle_apply_rootedWord hc a hcardc, hword,
      ← cycle_apply_rootedWord hd b hcardd]
  · rw [Equiv.Perm.notMem_support.mp hi, Equiv.Perm.notMem_support.mp (hs ▸ hi)]

omit [Fintype ι] [DecidableEq ι] in
theorem perm_pow_apply_shift (c : Equiv.Perm ι) (a : ι) (m : ℕ) :
    (c ^ m) (c a) = (c ^ (m + 1)) a := by
  rw [pow_succ]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem reversePathWeight_orbit (S : Profile ι) (c : Equiv.Perm ι) (a : ι) (n : ℕ) :
    reversePathWeight S n a ((c ^ (n + 1)) a)
        (fun t => (c ^ (t.val + 1)) a) =
      ∏ t : Fin (n + 1), S (c ((c ^ t.val) a)) ((c ^ t.val) a) := by
  induction n generalizing a with
  | zero => simp [reversePathWeight]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change S (c a) a * reversePathWeight S n (c a) ((c ^ (n + 1 + 1)) a)
      (fun t : Fin n => (c ^ (t.val + 1 + 1)) a) = _
    have h := congrArg (fun x : ℝ => S (c a) a * x) (ih (c a))
    simpa only [reversePathWeight, Fin.tail, Fin.cons_zero, Fin.val_zero, zero_add,
      Fin.val_succ, pow_zero, Equiv.Perm.one_apply, pow_one,
      perm_pow_apply_shift, Nat.add_assoc] using h

theorem closedWalkWeight_rootedCycle (S : Profile ι) {c : Equiv.Perm ι}
    (hc : c.IsCycle) (a : ι) (ha : a ∈ c.support) {n : ℕ}
    (hcard : c.support.card = n + 1) :
    closedWalkWeight S n (rootedCycleWord c a n) = permutationActivity S c.support c := by
  have hend : (c ^ (n + 1)) a = a := by
    rw [← hcard]
    exact (cycle_isCycleOn_support hc).pow_card_apply ha
  have hpath := reversePathWeight_orbit S c a n
  rw [hend] at hpath
  change reversePathWeight S n a a (fun t => (c ^ (t.val + 1)) a) = _
  rw [hpath]
  have hp := (cycleOrbitEquiv hc a ha).prod_comp (fun i : c.support => S (c i) i)
  simp only [cycleOrbitEquiv, Equiv.ofBijective_apply] at hp
  have hprod : (∏ t : Fin c.support.card, S (c ((c ^ t.val) a)) ((c ^ t.val) a)) =
      ∏ i ∈ c.support, S (c i) i := by
    exact hp.trans (Finset.prod_subtype c.support (fun _ => Iff.rfl) (fun i => S (c i) i)).symm
  rw [hcard] at hprod
  exact hprod

end EllipticLaw
