module

public import EllipticLaw.Basic

/-!
# Appendix A.1: removing a prescribed subset from a subset sum
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def subsetRemovalEquiv (K J : Finset ι) (hK : K ⊆ J) :
    {I : Finset ι // I ∈ J.powerset ∧ K ⊆ I} ≃
      {L : Finset ι // L ∈ (J \ K).powerset} where
  toFun I := ⟨I.1 \ K, Finset.mem_powerset.mpr (fun i hi =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp I.property.1) (Finset.mem_sdiff.mp hi).1,
      (Finset.mem_sdiff.mp hi).2⟩)⟩
  invFun L := ⟨K ∪ L.1, ⟨Finset.mem_powerset.mpr (fun i hi =>
    (Finset.mem_union.mp hi).elim (fun hi => hK hi)
      (fun hi => (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp L.property) hi)).1)),
    Finset.subset_union_left⟩⟩
  left_inv I := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun hi => I.property.2 hi) And.left
    · intro hi
      by_cases hk : i ∈ K
      · exact Or.inl hk
      · exact Or.inr ⟨hi, hk⟩
  right_inv L := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact False.elim (hn h)
      · exact h
    · intro hi
      exact ⟨Or.inr hi, (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp L.property) hi)).2⟩

theorem sum_supersets_sdiff (K J : Finset ι) (hK : K ⊆ J) (f : Finset ι → ℝ) :
    (∑ I ∈ J.powerset.filter (fun I => K ⊆ I), f (I \ K)) =
      ∑ L ∈ (J \ K).powerset, f L := by
  classical
  calc
    _ = ∑ I : {I : Finset ι // I ∈ J.powerset ∧ K ⊆ I}, f (I.1 \ K) :=
      Finset.sum_subtype _ (by intro I; simp) _
    _ = ∑ L : {L : Finset ι // L ∈ (J \ K).powerset}, f L.1 :=
      (subsetRemovalEquiv K J hK).sum_comp (fun L => f L.1)
    _ = _ := (Finset.sum_subtype (J \ K).powerset (fun _ => Iff.rfl) f).symm

omit [Fintype ι] in
theorem sum_subsets_swap (J : Finset ι) (f : Finset ι → Finset ι → ℝ) :
    (∑ I ∈ J.powerset, ∑ K ∈ I.powerset, f I K) =
      ∑ K ∈ J.powerset, ∑ I ∈ J.powerset.filter (fun I => K ⊆ I), f I K := by
  classical
  calc
    _ = ∑ I ∈ J.powerset, ∑ K ∈ J.powerset, if K ⊆ I then f I K else 0 := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [← Finset.sum_filter]
      congr 1
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hI), h⟩, And.right⟩
    _ = ∑ K ∈ J.powerset, ∑ I ∈ J.powerset, if K ⊆ I then f I K else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_filter]

omit [Fintype ι] in
theorem complement_sdiff_decomposition (J I K : Finset ι) (hK : K ⊆ I) :
    J \ I = (J \ K) \ (I \ K) := by
  ext i
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hj, hi⟩
    exact ⟨⟨hj, fun hk => hi (hK hk)⟩, fun h => hi h.1⟩
  · rintro ⟨⟨hj, hk⟩, hi⟩
    exact ⟨hj, fun h => hi ⟨h, hk⟩⟩

end EllipticLaw
