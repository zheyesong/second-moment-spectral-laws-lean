module

public import EllipticLaw.Appendix.CompatiblePermutationEquiv
public import EllipticLaw.Appendix.SupportIncidence

/-!
# Appendix A.1: the canonical active support of a permutation

For a prescribed invariant vertex set, active fixed points determine diagonal
blocks and active permutation edges determine unordered pair blocks. This
recovers the block set of every compatible active configuration uniquely.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {n : ℕ}

def cycleBlockSupport (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Finset (MatrixBlockIndex n) := by
  classical
  exact Finset.univ.filter (fun b => match b with
    | .inl i => i ∈ I ∧ σ i = i
    | .inr e => e.1.1 ∈ I ∧ (σ e.1.2 = e.1.1 ∨ σ e.1.1 = e.1.2))

@[simp] theorem mem_cycleBlockSupport_diagonal (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Sum.inl i ∈ cycleBlockSupport I σ ↔ i ∈ I ∧ σ i = i := by
  simp [cycleBlockSupport]

@[simp] theorem mem_cycleBlockSupport_pair (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (e : UpperEdge n) :
    Sum.inr e ∈ cycleBlockSupport I σ ↔
      e.1.1 ∈ I ∧ (σ e.1.2 = e.1.1 ∨ σ e.1.1 = e.1.2) := by
  simp [cycleBlockSupport]

theorem SupportCompatible.cycleBlockSupport_eq
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    cycleBlockSupport (supportVertices B) σ = B := by
  ext b
  cases b with
  | inl i => rw [mem_cycleBlockSupport_diagonal, hB.diagonal_active_iff]; tauto
  | inr e => rw [mem_cycleBlockSupport_pair, hB.pair_active_iff]; tauto

theorem supportVertices_cycleBlockSupport (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hI : ∀ i, σ i ∈ I ↔ i ∈ I) : supportVertices (cycleBlockSupport I σ) = I := by
  ext i
  rw [mem_supportVertices_iff]
  constructor
  · rintro (hd | ⟨e, he, hi⟩)
    · exact ((mem_cycleBlockSupport_diagonal I σ i).mp hd).1
    · obtain ⟨hf, hsel⟩ := (mem_cycleBlockSupport_pair I σ e).mp he
      have hs : e.1.2 ∈ I := by
        rcases hsel with h | h
        · exact (hI _).mp (h.symm ▸ hf)
        · exact h ▸ (hI _).mpr hf
      rcases hi with rfl | rfl
      · exact hf
      · exact hs
  · intro hi
    by_cases hfix : σ i = i
    · exact Or.inl ((mem_cycleBlockSupport_diagonal I σ i).mpr ⟨hi, hfix⟩)
    · rcases lt_or_gt_of_ne hfix with hlt | hgt
      · let e : UpperEdge n := ⟨(σ i, i), hlt⟩
        exact Or.inr ⟨e, (mem_cycleBlockSupport_pair I σ e).mpr
          ⟨(hI i).mpr hi, Or.inl rfl⟩, Or.inr rfl⟩
      · let e : UpperEdge n := ⟨(i, σ i), hgt⟩
        exact Or.inr ⟨e, (mem_cycleBlockSupport_pair I σ e).mpr
          ⟨hi, Or.inr rfl⟩, Or.inl rfl⟩

theorem cycleBlockSupport_compatible (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hout : ∀ i ∉ I, σ (σ i) = i) : SupportCompatible σ (cycleBlockSupport I σ) := by
  constructor
  · intro i hi
    exact ((mem_cycleBlockSupport_diagonal I σ i).mp hi).2
  · intro e
    constructor
    · intro he
      exact ((mem_cycleBlockSupport_pair I σ e).mp he).2
    · intro he
      by_cases hi : e.1.1 ∈ I
      · have hu : σ e.1.2 ≠ e.1.1 := fun h => he
          ((mem_cycleBlockSupport_pair I σ e).mpr ⟨hi, Or.inl h⟩)
        have hl : σ e.1.1 ≠ e.1.2 := fun h => he
          ((mem_cycleBlockSupport_pair I σ e).mpr ⟨hi, Or.inr h⟩)
        exact iff_of_false hu hl
      · have htwo := hout e.1.1 hi
        constructor
        · intro h
          exact (σ.injective (h.trans htwo.symm)).symm
        · intro h
          rw [← h]
          exact htwo

theorem subtypeCongr_active_vertices (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) (i : Fin n) :
    (ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) i ∈ I ↔ i ∈ I := by
  by_cases hi : i ∈ I
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
    exact iff_of_true (ρ ⟨i, hi⟩).property hi
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    exact Iff.rfl

theorem subtypeCongr_identity_on_complement (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) (i : Fin n) (hi : i ∉ I) :
    (ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) i = i := by
  rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
  rfl

theorem cycleBlockSupport_subtypeCongr_compatible (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) :
    SupportCompatible (ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}))
      (cycleBlockSupport I (ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}))) := by
  apply cycleBlockSupport_compatible
  intro i hi
  rw [subtypeCongr_identity_on_complement I ρ i hi,
    subtypeCongr_identity_on_complement I ρ i hi]

end EllipticLaw
