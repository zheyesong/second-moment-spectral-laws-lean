module

public import EllipticLaw.Appendix.ActiveSupportFactors

/-!
# Appendix A.1: invariant vertices of an active support

Compatibility forces the active vertices to be invariant under the permutation.
On the complementary vertices the permutation is an involution, so exactly the
mean transpositions remain there. This is the structural reason that the
matching polynomial occurs on the complement of the active vertex set.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}

def supportVertices (B : Finset (MatrixBlockIndex n)) : Finset (Fin n) :=
  B.biUnion (fun b => match b with
    | .inl i => {i}
    | .inr e => {e.1.1, e.1.2})

theorem mem_supportVertices_iff (B : Finset (MatrixBlockIndex n)) (i : Fin n) :
    i ∈ supportVertices B ↔ Sum.inl i ∈ B ∨
      ∃ e : UpperEdge n, Sum.inr e ∈ B ∧ (i = e.1.1 ∨ i = e.1.2) := by
  constructor
  · intro hi
    obtain ⟨b, hb, hi⟩ := Finset.mem_biUnion.mp hi
    cases b with
    | inl j =>
      have hij : i = j := by simpa using hi
      exact Or.inl (hij ▸ hb)
    | inr e =>
      exact Or.inr ⟨e, hb, by simpa using hi⟩
  · rintro (hi | ⟨e, he, hi⟩)
    · exact Finset.mem_biUnion.mpr ⟨Sum.inl i, hi, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨Sum.inr e, he, by simpa using hi⟩

theorem diagonal_mem_supportVertices {B : Finset (MatrixBlockIndex n)} {i : Fin n}
    (hi : Sum.inl i ∈ B) : i ∈ supportVertices B :=
  (mem_supportVertices_iff B i).mpr (Or.inl hi)

theorem pair_fst_mem_supportVertices {B : Finset (MatrixBlockIndex n)} {e : UpperEdge n}
    (he : Sum.inr e ∈ B) : e.1.1 ∈ supportVertices B :=
  (mem_supportVertices_iff B _).mpr (Or.inr ⟨e, he, Or.inl rfl⟩)

theorem pair_snd_mem_supportVertices {B : Finset (MatrixBlockIndex n)} {e : UpperEdge n}
    (he : Sum.inr e ∈ B) : e.1.2 ∈ supportVertices B :=
  (mem_supportVertices_iff B _).mpr (Or.inr ⟨e, he, Or.inr rfl⟩)

/-- Missing either endpoint from the active vertices forces a selected edge to
be a transposition, since its unordered block must be inactive. -/
theorem SupportCompatible.apply_apply_of_missing_endpoint
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (i : Fin n) (hi : i ∉ supportVertices B ∨ σ i ∉ supportVertices B) : σ (σ i) = i := by
  by_cases hfix : σ i = i
  · rw [hfix, hfix]
  · rcases lt_or_gt_of_ne hfix with hlt | hgt
    · let e : UpperEdge n := ⟨(σ i, i), hlt⟩
      have he : Sum.inr e ∉ B := by
        intro he
        rcases hi with hi | hi
        · exact hi (pair_snd_mem_supportVertices he)
        · exact hi (pair_fst_mem_supportVertices he)
      have hiff := (hB.2 e).2 he
      exact hiff.mp rfl
    · let e : UpperEdge n := ⟨(i, σ i), hgt⟩
      have he : Sum.inr e ∉ B := by
        intro he
        rcases hi with hi | hi
        · exact hi (pair_fst_mem_supportVertices he)
        · exact hi (pair_snd_mem_supportVertices he)
      have hiff := (hB.2 e).2 he
      exact hiff.mpr rfl

theorem SupportCompatible.mapsTo_active_vertices
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    ∀ i ∈ supportVertices B, σ i ∈ supportVertices B := by
  intro i hi
  by_contra hout
  have htwo : σ (σ i) = i := hB.apply_apply_of_missing_endpoint i (Or.inr hout)
  rcases (mem_supportVertices_iff B i).mp hi with hdiag | ⟨e, he, hie⟩
  · exact hout ((hB.1 i hdiag).symm ▸ hi)
  · have hu := (hB.2 e).1 he
    have hf := pair_fst_mem_supportVertices he
    have hs := pair_snd_mem_supportVertices he
    rcases hie with rfl | rfl
    · rcases hu with hu | hl
      · have heq : e.1.2 = σ e.1.1 := σ.injective (hu.trans htwo.symm)
        exact hout (heq ▸ hs)
      · exact hout (hl.symm ▸ hs)
    · rcases hu with hu | hl
      · exact hout (hu.symm ▸ hf)
      · have heq : e.1.1 = σ e.1.2 := σ.injective (hl.trans htwo.symm)
        exact hout (heq ▸ hf)

theorem SupportCompatible.active_vertices_iff
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (i : Fin n) : σ i ∈ supportVertices B ↔ i ∈ supportVertices B := by
  constructor
  · intro hsi
    by_contra hi
    have htwo := hB.apply_apply_of_missing_endpoint i (Or.inl hi)
    have hii := hB.mapsTo_active_vertices (σ i) hsi
    exact hi (htwo ▸ hii)
  · exact hB.mapsTo_active_vertices i

/-- The permutation restricted to inactive vertices is an involution. -/
theorem SupportCompatible.involutive_on_complement
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    ∀ i ∉ supportVertices B, σ (σ i) = i := by
  intro i hi
  exact hB.apply_apply_of_missing_endpoint i (Or.inl hi)

def SupportCompatible.activePermutation {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    Equiv.Perm {i : Fin n // i ∈ supportVertices B} :=
  σ.subtypePerm (fun i => hB.active_vertices_iff i)

def SupportCompatible.complementPermutation {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    Equiv.Perm {i : Fin n // i ∉ supportVertices B} :=
  σ.subtypePerm (fun i => not_congr (hB.active_vertices_iff i))

theorem SupportCompatible.complementPermutation_involutive
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    Function.Involutive hB.complementPermutation := by
  intro i
  apply Subtype.ext
  change σ (σ i) = i
  exact hB.involutive_on_complement i i.property

theorem SupportCompatible.permutation_eq_subtypeCongr
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    hB.activePermutation.subtypeCongr hB.complementPermutation = σ := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ supportVertices B
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
    rfl
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    rfl

theorem SupportCompatible.sign_decomposition
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    Equiv.Perm.sign σ = Equiv.Perm.sign hB.activePermutation *
      Equiv.Perm.sign hB.complementPermutation := by
  have hinst : Finset.Subtype.fintype (supportVertices B) =
      Subtype.fintype (fun i : Fin n => i ∈ supportVertices B) := Subsingleton.elim _ _
  have hsign := Equiv.Perm.sign_subtypeCongr hB.activePermutation hB.complementPermutation
  rw [← hinst] at hsign
  exact (congrArg Equiv.Perm.sign hB.permutation_eq_subtypeCongr).symm.trans
    hsign

/-- Changing only the inactive involution does not change which active support
is admissible. This is the independence needed to sum its mean transpositions. -/
theorem SupportCompatible.replace_inactive
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (π : Equiv.Perm (Fin n))
    (hactive : ∀ i ∈ supportVertices B, π i = σ i)
    (hinactive : ∀ i ∉ supportVertices B, π (π i) = i) : SupportCompatible π B := by
  constructor
  · intro i hi
    rw [hactive i (diagonal_mem_supportVertices hi)]
    exact hB.1 i hi
  · intro e
    constructor
    · intro he
      rw [hactive _ (pair_fst_mem_supportVertices he),
        hactive _ (pair_snd_mem_supportVertices he)]
      exact (hB.2 e).1 he
    · intro he
      by_cases hf : e.1.1 ∈ supportVertices B
      · by_cases hs : e.1.2 ∈ supportVertices B
        · rw [hactive _ hf, hactive _ hs]
          exact (hB.2 e).2 he
        · have htwo := hinactive e.1.2 hs
          constructor
          · intro h
            rw [← h]
            exact htwo
          · intro h
            exact (π.injective (h.trans htwo.symm)).symm
      · have htwo := hinactive e.1.1 hf
        constructor
        · intro h
          exact (π.injective (h.trans htwo.symm)).symm
        · intro h
          rw [← h]
          exact htwo

theorem SupportCompatible.assemble_compatible
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (τ : Equiv.Perm {i : Fin n // i ∉ supportVertices B}) (hτ : Function.Involutive τ) :
    SupportCompatible (hB.activePermutation.subtypeCongr τ) B := by
  apply hB.replace_inactive
  · intro i hi
    rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
    rfl
  · intro i hi
    let x : {i : Fin n // i ∉ supportVertices B} := ⟨i, hi⟩
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    rw [Equiv.Perm.subtypeCongr.right_apply _ _ (τ x).property]
    exact congrArg Subtype.val (hτ x)

/-- In particular all inactive transpositions may first be replaced by the
identity, leaving the same active component. -/
theorem SupportCompatible.erase_inactive
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    SupportCompatible (hB.activePermutation.subtypeCongr (1 :
      Equiv.Perm {i : Fin n // i ∉ supportVertices B})) B :=
  hB.assemble_compatible 1 (fun _ => rfl)

end EllipticLaw
