module

public import EllipticLaw.Appendix.SupportIncidence

/-!
# Appendix A.1: permutations with the same unordered support

On every active vertex a compatible permutation must follow either the
forward or backward edge of any other compatible permutation. Consequently
fixed points and transpositions cannot change within a support class.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {n : ℕ}

theorem SupportCompatible.apply_eq_forward_or_backward
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) : π i = σ i ∨ π i = σ.symm i := by
  by_cases hfix : π i = i
  · have hb := (hπ.active_fixed_vertex_iff i hfix).mp hi
    exact Or.inl (hfix.trans (hσ.1 i hb).symm)
  · rcases lt_or_gt_of_ne hfix with hlt | hgt
    · let e : UpperEdge n := ⟨(π i, i), hlt⟩
      have he : Sum.inr e ∈ B := (hπ.pair_active_iff e).mpr
        ⟨Or.inl rfl, hπ.mapsTo_active_vertices i hi⟩
      rcases (hσ.2 e).1 he with h | h
      · exact Or.inl h.symm
      · exact Or.inr (σ.eq_symm_apply.mpr h)
    · let e : UpperEdge n := ⟨(i, π i), hgt⟩
      have he : Sum.inr e ∈ B := (hπ.pair_active_iff e).mpr ⟨Or.inr rfl, hi⟩
      rcases (hσ.2 e).1 he with h | h
      · exact Or.inr (σ.eq_symm_apply.mpr h)
      · exact Or.inl h.symm

theorem SupportCompatible.fixed_iff_on_active
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) : σ i = i ↔ π i = i := by
  constructor
  · intro h
    exact hπ.1 i ((hσ.active_fixed_vertex_iff i h).mp hi)
  · intro h
    exact hσ.1 i ((hπ.active_fixed_vertex_iff i h).mp hi)

theorem SupportCompatible.transposition_preserved
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i j : Fin n) (hi : i ∈ supportVertices B) (hj : j ∈ supportVertices B)
    (hij : σ i = j) (hji : σ j = i) : π i = j ∧ π j = i := by
  constructor
  · rcases hσ.apply_eq_forward_or_backward hπ i hi with h | h
    · exact h.trans hij
    · exact h.trans ((σ.eq_symm_apply.mpr hji).symm)
  · rcases hσ.apply_eq_forward_or_backward hπ j hj with h | h
    · exact h.trans hji
    · exact h.trans ((σ.eq_symm_apply.mpr hij).symm)

/-- In a shared active pair, being used in both directions is independent of
the chosen compatible permutation. No third-order pair moments are needed. -/
theorem SupportCompatible.active_transposition_iff
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (e : UpperEdge n) (he : Sum.inr e ∈ B) :
    (σ e.1.1 = e.1.2 ∧ σ e.1.2 = e.1.1) ↔
      (π e.1.1 = e.1.2 ∧ π e.1.2 = e.1.1) := by
  constructor
  · rintro ⟨hf, hb⟩
    exact hσ.transposition_preserved hπ _ _
      (pair_fst_mem_supportVertices he) (pair_snd_mem_supportVertices he) hf hb
  · rintro ⟨hf, hb⟩
    exact hπ.transposition_preserved hσ _ _
      (pair_fst_mem_supportVertices he) (pair_snd_mem_supportVertices he) hf hb

theorem SupportCompatible.inverse_compatible
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) : SupportCompatible σ.symm B := by
  constructor
  · intro i hi
    exact σ.symm_apply_eq.mpr (hσ.1 i hi).symm
  · intro e
    have hu : σ.symm e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2 := by
      rw [Equiv.symm_apply_eq]
      exact eq_comm
    have hl : σ.symm e.1.1 = e.1.2 ↔ σ e.1.2 = e.1.1 := by
      rw [Equiv.symm_apply_eq]
      exact eq_comm
    constructor
    · intro he
      rw [hu, hl]
      exact ((hσ.2 e).1 he).symm
    · intro he
      rw [hu, hl]
      exact ((hσ.2 e).2 he).symm

theorem SupportCompatible.forward_propagates
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) (hforward : π i = σ i) :
    π (σ i) = σ (σ i) := by
  have hsi := hσ.mapsTo_active_vertices i hi
  rcases hσ.apply_eq_forward_or_backward hπ (σ i) hsi with h | h
  · exact h
  · have hb : π (σ i) = i := by simpa only [Equiv.symm_apply_apply] using h
    have htwo := hπ.transposition_preserved hσ i (σ i) hi hsi hforward hb
    exact hb.trans htwo.2.symm

theorem SupportCompatible.forward_on_sameCycle
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) (hforward : π i = σ i)
    (j : Fin n) (hj : σ.SameCycle i j) : π j = σ j := by
  have hind (m : ℕ) : (σ ^ m) i ∈ supportVertices B ∧ π ((σ ^ m) i) = σ ((σ ^ m) i) := by
    induction m with
    | zero => simpa using And.intro hi hforward
    | succ m hm =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨hσ.mapsTo_active_vertices _ hm.1, hσ.forward_propagates hπ _ hm.1 hm.2⟩
  obtain ⟨m, hm⟩ := hj.exists_nat_pow_eq
  exact hm ▸ (hind m).2

/-- An unordered simple cycle admits precisely a forward or backward
orientation. The choice cannot vary from vertex to vertex along that cycle. -/
theorem SupportCompatible.orientation_constant_on_cycle
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) :
    (∀ j, σ.SameCycle i j → π j = σ j) ∨
      (∀ j, σ.SameCycle i j → π j = σ.symm j) := by
  rcases hσ.apply_eq_forward_or_backward hπ i hi with hf | hb
  · exact Or.inl (hσ.forward_on_sameCycle hπ i hi hf)
  · refine Or.inr (fun j hj => ?_)
    exact hσ.inverse_compatible.forward_on_sameCycle hπ i hi hb j
      (Equiv.Perm.sameCycle_inv.mpr hj)

end EllipticLaw
