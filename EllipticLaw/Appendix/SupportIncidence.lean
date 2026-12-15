module

public import EllipticLaw.Appendix.SupportGeometry

/-!
# Appendix A.1: incidence rules on active vertices

An inactive transposition has no active endpoint. Likewise a fixed active
vertex must carry its active diagonal. These facts isolate all nontrivial
inactive mean factors on the complementary vertex set.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {n : ℕ}

theorem selectedEdge_partner_of_transposition (σ : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : σ i = j) (hji : σ j = i) (f : UpperEdge n)
    (hf : σ f.1.2 = f.1.1 ∨ σ f.1.1 = f.1.2)
    (hi : i = f.1.1 ∨ i = f.1.2) :
    (f.1.1 = i ∧ f.1.2 = j) ∨ (f.1.1 = j ∧ f.1.2 = i) := by
  rcases hi with rfl | rfl
  · rcases hf with hu | hl
    · exact Or.inl ⟨rfl, σ.injective (hu.trans hji.symm)⟩
    · exact Or.inl ⟨rfl, hl.symm.trans hij⟩
  · rcases hf with hu | hl
    · exact Or.inr ⟨hu.symm.trans hij, rfl⟩
    · exact Or.inr ⟨σ.injective (hl.trans hji.symm), rfl⟩

theorem SupportCompatible.inactive_transposition_not_active
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (e : UpperEdge n) (he : Sum.inr e ∉ B)
    (hforward : σ e.1.1 = e.1.2) (hback : σ e.1.2 = e.1.1) :
    e.1.1 ∉ supportVertices B ∧ e.1.2 ∉ supportVertices B := by
  have hfst : e.1.1 ∉ supportVertices B := by
    intro hi
    rcases (mem_supportVertices_iff B e.1.1).mp hi with hdiag | ⟨f, hf, hif⟩
    · have heq : e.1.1 = e.1.2 := (hB.1 _ hdiag).symm.trans hforward
      exact (ne_of_lt e.property) heq
    · have hp := selectedEdge_partner_of_transposition σ e.1.1 e.1.2 hforward hback f
        ((hB.2 f).1 hf) hif
      rcases hp with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
      · have hfe : f = e := Subtype.ext (Prod.ext hf1 hf2)
        exact he (hfe ▸ hf)
      · have hlt : e.1.2 < e.1.1 := by simpa only [hf1, hf2] using f.property
        exact lt_asymm e.property hlt
  refine ⟨hfst, ?_⟩
  intro hs
  have hi : σ e.1.1 ∈ supportVertices B := hforward.symm ▸ hs
  exact hfst ((hB.active_vertices_iff _).mp hi)

theorem SupportCompatible.active_fixed_vertex_iff
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (i : Fin n) (hfix : σ i = i) :
    i ∈ supportVertices B ↔ Sum.inl i ∈ B := by
  constructor
  · intro hi
    rcases (mem_supportVertices_iff B i).mp hi with hdiag | ⟨f, hf, hif⟩
    · exact hdiag
    · have hp := selectedEdge_partner_of_transposition σ i i hfix hfix f ((hB.2 f).1 hf) hif
      rcases hp with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ <;>
        exact False.elim ((ne_of_lt f.property) (hf1.trans hf2.symm))
  · exact diagonal_mem_supportVertices

theorem SupportCompatible.diagonal_active_iff
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (i : Fin n) : Sum.inl i ∈ B ↔ σ i = i ∧ i ∈ supportVertices B := by
  constructor
  · intro hi
    exact ⟨hB.1 i hi, diagonal_mem_supportVertices hi⟩
  · rintro ⟨hfix, hi⟩
    exact (hB.active_fixed_vertex_iff i hfix).mp hi

/-- An active pair is exactly a selected pair incident to the active vertices. -/
theorem SupportCompatible.pair_active_iff
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (e : UpperEdge n) :
    Sum.inr e ∈ B ↔ (σ e.1.2 = e.1.1 ∨ σ e.1.1 = e.1.2) ∧ e.1.1 ∈ supportVertices B := by
  constructor
  · intro he
    exact ⟨(hB.2 e).1 he, pair_fst_mem_supportVertices he⟩
  · rintro ⟨hsel, hi⟩
    by_contra he
    have hiff := (hB.2 e).2 he
    have hu : σ e.1.2 = e.1.1 := hsel.elim id hiff.mpr
    have hl : σ e.1.1 = e.1.2 := hiff.mp hu
    exact (hB.inactive_transposition_not_active e he hl hu).1 hi

theorem SupportCompatible.inactive_pair_inside_unselected
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (e : UpperEdge n) (he : Sum.inr e ∉ B) (hi : e.1.1 ∈ supportVertices B) :
    σ e.1.2 ≠ e.1.1 ∧ σ e.1.1 ≠ e.1.2 := by
  constructor
  · intro hu
    exact he ((hB.pair_active_iff e).mpr ⟨Or.inl hu, hi⟩)
  · intro hl
    exact he ((hB.pair_active_iff e).mpr ⟨Or.inr hl, hi⟩)

end EllipticLaw
