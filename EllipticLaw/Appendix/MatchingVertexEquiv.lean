module

public import EllipticLaw.Appendix.MatchingDeletion

/-!
# Appendix A.1-A.2: the vertex-deletion matching bijection

A new vertex is either unmatched, or matched to one unique old vertex. In
the latter case deleting their edge leaves a matching on the remaining set.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

abbrev MatchingsOn (J : Finset ι) := {M : Finset (ι × ι) // IsMatching J M}

noncomputable instance matchingsOnFintype (J : Finset ι) : Fintype (MatchingsOn J) :=
  Fintype.subtype (matchings J) (mem_matchings_iff J)

abbrev VertexMatchingData (J : Finset ι) :=
  MatchingsOn J ⊕ ((j : {j // j ∈ J}) × MatchingsOn (J.erase j))

theorem insert_erase_orderedPair_vertices (J : Finset ι) {i : ι} (hi : i ∉ J) (j : ι) :
    (((insert i J).erase (orderedPair i j).1).erase (orderedPair i j).2) = J.erase j := by
  rw [erase_orderedPair_vertices, Finset.erase_insert hi]

def encodeVertexMatching (J : Finset ι) (i : ι) (hi : i ∉ J) :
    VertexMatchingData J → MatchingsOn (insert i J)
  | .inl M => ⟨M.1, M.property.mono_vertices (Finset.subset_insert _ _)⟩
  | .inr ⟨j, M⟩ => ⟨insert (orderedPair i j) M.1, by
      have hm : IsMatching (((insert i J).erase i).erase j) M.1 := by
        rw [Finset.erase_insert hi]
        exact M.property
      exact hm.insert_orderedPair (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem j.property) (fun h => hi (h.symm ▸ j.property))⟩

theorem encodeVertexMatching_partner_left (J : Finset ι) (i : ι) (hi : i ∉ J)
    (M : MatchingsOn J) : matchingPartner (encodeVertexMatching J i hi (.inl M)).1 i = i := by
  simp [encodeVertexMatching, matchingPartner, M.property.unmatched_of_not_mem hi]

theorem encodeVertexMatching_partner_right (J : Finset ι) (i : ι) (hi : i ∉ J)
    (j : {j // j ∈ J}) (M : MatchingsOn (J.erase j)) :
    matchingPartner (encodeVertexMatching J i hi (.inr ⟨j, M⟩)).1 i = j := by
  apply matchingPartner_eq_of_relation (encodeVertexMatching J i hi (.inr ⟨j, M⟩)).property
  rw [(encodeVertexMatching J i hi (.inr ⟨j, M⟩)).property.relation_iff_orderedPair_mem]
  exact Finset.mem_insert_self _ _

theorem orderedPair_not_mem_residual (J : Finset ι) (i : ι) (hi : i ∉ J)
    (j : {j // j ∈ J}) (M : MatchingsOn (J.erase j)) : orderedPair i j ∉ M.1 := by
  intro he
  have hM := M.property.mono_vertices (Finset.erase_subset _ _)
  have hrel := (hM.relation_iff_orderedPair_mem i j).mpr he
  exact hM.unmatched_of_not_mem hi ⟨j, hrel⟩

theorem encodeVertexMatching_injective (J : Finset ι) (i : ι) (hi : i ∉ J) :
    Function.Injective (encodeVertexMatching J i hi) := by
  intro A C h
  have hp := congrArg (fun M : MatchingsOn (insert i J) => matchingPartner M.1 i) h
  cases A with
  | inl M =>
    cases C with
    | inl N =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact congrArg (fun Q : MatchingsOn (insert i J) => Q.1) h
    | inr p =>
      obtain ⟨j, N⟩ := p
      rw [encodeVertexMatching_partner_left, encodeVertexMatching_partner_right] at hp
      exact False.elim (hi (hp.symm ▸ j.property))
  | inr p =>
    obtain ⟨j, M⟩ := p
    cases C with
    | inl N =>
      rw [encodeVertexMatching_partner_right, encodeVertexMatching_partner_left] at hp
      exact False.elim (hi (hp ▸ j.property))
    | inr p =>
      obtain ⟨k, N⟩ := p
      rw [encodeVertexMatching_partner_right, encodeVertexMatching_partner_right] at hp
      have hjk : j = k := Subtype.ext hp
      cases hjk
      have hMN : M = N := by
        apply Subtype.ext
        have hm := congrArg (fun M : MatchingsOn (insert i J) => M.1.erase (orderedPair i j)) h
        simpa only [encodeVertexMatching, Finset.erase_insert
          (orderedPair_not_mem_residual J i hi j M), Finset.erase_insert
          (orderedPair_not_mem_residual J i hi j N)] using hm
      exact congrArg (fun M => Sum.inr (Sigma.mk j M)) hMN

theorem encodeVertexMatching_surjective (J : Finset ι) (i : ι) (hi : i ∉ J) :
    Function.Surjective (encodeVertexMatching J i hi) := by
  intro M
  by_cases hm : ∃ j, matchingRelation M.1 i j
  · obtain ⟨j, hj⟩ := hm
    have hne : i ≠ j := M.property.relation_ne hj
    have hjJ : j ∈ J := by
      have hjI : j ∈ insert i J := by
        rcases hj with h | h
        · exact (M.property.1 _ h).2.1
        · exact (M.property.1 _ h).1
      exact (Finset.mem_insert.mp hjI).resolve_left (Ne.symm hne)
    have he : orderedPair i j ∈ M.1 := (M.property.relation_iff_orderedPair_mem i j).mp hj
    have hr : IsMatching (J.erase j) (M.1.erase (orderedPair i j)) := by
      have h := M.property.erase_edge_endpoints he
      rwa [insert_erase_orderedPair_vertices J hi j] at h
    refine ⟨.inr ⟨⟨j, hjJ⟩, ⟨M.1.erase (orderedPair i j), hr⟩⟩, ?_⟩
    apply Subtype.ext
    exact Finset.insert_erase he
  · have hr : IsMatching J M.1 := by
      have h := M.property.erase_unmatched_vertex i hm
      rwa [Finset.erase_insert hi] at h
    exact ⟨.inl ⟨M.1, hr⟩, Subtype.ext rfl⟩

def vertexMatchingEquiv (J : Finset ι) (i : ι) (hi : i ∉ J) :
    VertexMatchingData J ≃ MatchingsOn (insert i J) :=
  Equiv.ofBijective (encodeVertexMatching J i hi)
    ⟨encodeVertexMatching_injective J i hi, encodeVertexMatching_surjective J i hi⟩

end EllipticLaw
