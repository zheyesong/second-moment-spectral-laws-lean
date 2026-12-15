module

public import EllipticLaw.Appendix.MatchingInvolutions

/-!
# Appendix A.1-A.2: deleting vertices and edges from a matching

These bijection ingredients prove the matching-polynomial deletion recurrence.
An incident edge is represented canonically by its increasing endpoint pair.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

def orderedPair (i j : ι) : ι × ι := (min i j, max i j)

theorem orderedPair_symm (i j : ι) : orderedPair i j = orderedPair j i := by
  simp [orderedPair, min_comm, max_comm]

theorem orderedPair_of_lt {i j : ι} (h : i < j) : orderedPair i j = (i, j) := by
  simp [orderedPair, min_eq_left h.le, max_eq_right h.le]

theorem orderedPair_of_gt {i j : ι} (h : j < i) : orderedPair i j = (j, i) := by
  rw [orderedPair_symm]
  exact orderedPair_of_lt h

theorem orderedPair_strict {i j : ι} (h : i ≠ j) : (orderedPair i j).1 < (orderedPair i j).2 := by
  rcases lt_or_gt_of_ne h with h | h
  · simpa only [orderedPair_of_lt h] using h
  · simpa only [orderedPair_of_gt h] using h

theorem erase_orderedPair_vertices (J : Finset ι) (i j : ι) :
    (J.erase (orderedPair i j).1).erase (orderedPair i j).2 = (J.erase i).erase j := by
  by_cases h : i ≤ j
  · simp [orderedPair, min_eq_left h, max_eq_right h]
  · have h' : j ≤ i := (le_of_not_ge h)
    simp only [orderedPair, min_eq_right h', max_eq_left h']
    ext x
    simp only [Finset.mem_erase]
    tauto

theorem IsMatching.mono_vertices {J K : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) (hJK : J ⊆ K) : IsMatching K M := by
  refine ⟨?_, hM.2⟩
  intro e he
  exact ⟨hJK (hM.1 e he).1, hJK (hM.1 e he).2.1, (hM.1 e he).2.2⟩

theorem IsMatching.relation_iff_orderedPair_mem {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) (i j : ι) : matchingRelation M i j ↔ orderedPair i j ∈ M := by
  constructor
  · rintro (h | h)
    · rw [orderedPair_of_lt (hM.1 _ h).2.2]
      exact h
    · rw [orderedPair_of_gt (hM.1 _ h).2.2]
      exact h
  · intro h
    by_cases hij : i ≤ j
    · exact Or.inl (by simpa [orderedPair, min_eq_left hij, max_eq_right hij] using h)
    · have hji : j ≤ i := le_of_not_ge hij
      exact Or.inr (by simpa [orderedPair, min_eq_right hji, max_eq_left hji] using h)

theorem IsMatching.erase_edge_endpoints {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {e : ι × ι} (he : e ∈ M) :
    IsMatching ((J.erase e.1).erase e.2) (M.erase e) := by
  constructor
  · intro f hf
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
    have hd := hM.2 f hf e he hne
    refine ⟨Finset.mem_erase.mpr ⟨hd.2.1, Finset.mem_erase.mpr ⟨hd.1, (hM.1 f hf).1⟩⟩,
      Finset.mem_erase.mpr ⟨hd.2.2.2, Finset.mem_erase.mpr ⟨hd.2.2.1, (hM.1 f hf).2.1⟩⟩,
      (hM.1 f hf).2.2⟩
  · intro f hf g hg hne
    exact hM.2 f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg) hne

theorem IsMatching.insert_edge {J : Finset ι} {M : Finset (ι × ι)} {a b : ι}
    (hM : IsMatching ((J.erase a).erase b) M) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    IsMatching J (insert (a, b) M) := by
  constructor
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨ha, hb, hab⟩
    · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hM.1 e he).1),
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hM.1 e he).2.1), (hM.1 e he).2.2⟩
  · intro e he f hf hne
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hf with rfl | hf
    · exact False.elim (hne rfl)
    · have hx := (hM.1 f hf)
      have h1 := Finset.mem_erase.mp hx.1
      have h2 := Finset.mem_erase.mp hx.2.1
      exact ⟨Ne.symm (Finset.mem_erase.mp h1.2).1, Ne.symm (Finset.mem_erase.mp h2.2).1,
        Ne.symm h1.1, Ne.symm h2.1⟩
    · have hx := (hM.1 e he)
      have h1 := Finset.mem_erase.mp hx.1
      have h2 := Finset.mem_erase.mp hx.2.1
      exact ⟨(Finset.mem_erase.mp h1.2).1, h1.1, (Finset.mem_erase.mp h2.2).1, h2.1⟩
    · exact hM.2 e he f hf hne

theorem IsMatching.erase_unmatched_vertex {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) (i : ι) (hi : ¬∃ j, matchingRelation M i j) :
    IsMatching (J.erase i) M := by
  refine ⟨?_, hM.2⟩
  intro e he
  have h1 : e.1 ≠ i := by
    intro h
    exact hi ⟨e.2, Or.inl (by simpa only [← h, Prod.eta] using he)⟩
  have h2 : e.2 ≠ i := by
    intro h
    exact hi ⟨e.1, Or.inr (by simpa only [← h, Prod.eta] using he)⟩
  exact ⟨Finset.mem_erase.mpr ⟨h1, (hM.1 e he).1⟩,
    Finset.mem_erase.mpr ⟨h2, (hM.1 e he).2.1⟩, (hM.1 e he).2.2⟩

theorem IsMatching.unmatched_of_not_mem {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {i : ι} (hi : i ∉ J) : ¬∃ j, matchingRelation M i j := by
  rintro ⟨j, h | h⟩
  · exact hi (hM.1 _ h).1
  · exact hi (hM.1 _ h).2.1

theorem IsMatching.insert_orderedPair {J : Finset ι} {M : Finset (ι × ι)} {i j : ι}
    (hM : IsMatching ((J.erase i).erase j) M) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    IsMatching J (insert (orderedPair i j) M) := by
  have hm : IsMatching ((J.erase (orderedPair i j).1).erase (orderedPair i j).2) M := by
    rwa [erase_orderedPair_vertices]
  have hfirst : (orderedPair i j).1 ∈ J := by
    rcases le_total i j with h | h
    · simpa [orderedPair, min_eq_left h] using hi
    · simpa [orderedPair, min_eq_right h] using hj
  have hsecond : (orderedPair i j).2 ∈ J := by
    rcases le_total i j with h | h
    · simpa [orderedPair, max_eq_right h] using hj
    · simpa [orderedPair, max_eq_left h] using hi
  exact hm.insert_edge hfirst hsecond (orderedPair_strict hne)

end EllipticLaw
