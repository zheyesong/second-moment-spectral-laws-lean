module

public import EllipticLaw.Matching

/-!
# Appendix A.1: matchings as involutive permutations

This finite combinatorial bridge is used when collecting the mean
transpositions in the determinant expansion.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*}

def matchingRelation (M : Finset (ι × ι)) (i j : ι) : Prop :=
  (i, j) ∈ M ∨ (j, i) ∈ M

theorem matchingRelation_symm {M : Finset (ι × ι)} {i j : ι}
    (h : matchingRelation M i j) : matchingRelation M j i := h.symm

variable [LinearOrder ι]

theorem IsMatching.edges_eq_of_shared {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {e f : ι × ι} (he : e ∈ M) (hf : f ∈ M)
    (hshare : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : e = f := by
  by_contra hne
  have h := hM.2 e he f hf hne
  aesop

theorem IsMatching.relation_unique {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {i j k : ι}
    (hij : matchingRelation M i j) (hik : matchingRelation M i k) : j = k := by
  rcases hij with hij | hji <;> rcases hik with hik | hki
  · exact congrArg Prod.snd (hM.edges_eq_of_shared hij hik (Or.inl rfl))
  · have h := hM.edges_eq_of_shared hij hki (Or.inr (Or.inl rfl))
    exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  · have h := hM.edges_eq_of_shared hji hik (Or.inr (Or.inr (Or.inl rfl)))
    exact (congrArg Prod.fst h).trans (congrArg Prod.snd h)
  · exact congrArg Prod.fst (hM.edges_eq_of_shared hji hki (Or.inr (Or.inr (Or.inr rfl))))

theorem IsMatching.relation_ne {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {i j : ι} (h : matchingRelation M i j) : i ≠ j := by
  intro hij
  subst j
  rcases h with h | h <;> exact (lt_irrefl i) (hM.1 _ h).2.2

def matchingPartner (M : Finset (ι × ι)) (i : ι) : ι := by
  classical
  exact if h : ∃ j, matchingRelation M i j then Classical.choose h else i

theorem matchingPartner_eq_of_relation {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) {i j : ι} (hij : matchingRelation M i j) :
    matchingPartner M i = j := by
  have h : ∃ k, matchingRelation M i k := ⟨j, hij⟩
  rw [matchingPartner, dite_eq_left h]
  exact hM.relation_unique (Classical.choose_spec h) hij

theorem matchingPartner_involutive {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : Function.Involutive (matchingPartner M) := by
  intro i
  by_cases h : ∃ j, matchingRelation M i j
  · obtain ⟨j, hij⟩ := h
    rw [matchingPartner_eq_of_relation hM hij]
    exact matchingPartner_eq_of_relation hM (matchingRelation_symm hij)
  · simp [matchingPartner, h]

def matchingEquiv {J : Finset ι} (M : Finset (ι × ι)) (hM : IsMatching J M) :
    Equiv.Perm ι where
  toFun := matchingPartner M
  invFun := matchingPartner M
  left_inv := matchingPartner_involutive hM
  right_inv := matchingPartner_involutive hM

@[simp] theorem matchingEquiv_apply {J : Finset ι} (M : Finset (ι × ι))
    (hM : IsMatching J M) (i : ι) : matchingEquiv M hM i = matchingPartner M i := rfl

theorem matchingPartner_relation_of_ne {J : Finset ι} {M : Finset (ι × ι)}
    (_hM : IsMatching J M) {i j : ι} (hne : i ≠ j) (heq : matchingPartner M i = j) :
    matchingRelation M i j := by
  by_cases h : ∃ k, matchingRelation M i k
  · have hrel := Classical.choose_spec h
    rw [matchingPartner, dite_eq_left h] at heq
    rwa [heq] at hrel
  · have hi : matchingPartner M i = i := by simp [matchingPartner, h]
    exact False.elim (hne (hi.symm.trans heq))

variable [Fintype ι]

noncomputable instance involutivePermFintype :
    Fintype {σ : Equiv.Perm ι // Function.Involutive σ} := Fintype.ofFinite _

def involutionEdges (σ : Equiv.Perm ι) : Finset (ι × ι) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ σ e.1 = e.2)

theorem involutionEdges_isMatching (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) :
    IsMatching Finset.univ (involutionEdges σ) := by
  constructor
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, h.1⟩
  · intro e he f hf hne
    obtain ⟨helt, heq⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨hflt, hfq⟩ := (Finset.mem_filter.mp hf).2
    have heq' : σ e.2 = e.1 := by rw [← heq]; exact hσ e.1
    have hfq' : σ f.2 = f.1 := by rw [← hfq]; exact hσ f.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hne (Prod.ext h (by rw [← heq, ← hfq, h]))
    · intro h
      have h' : e.2 = f.1 := by rw [← heq, h, hfq']
      have hbad : e.1 < e.1 := by
        calc
          e.1 < e.2 := helt
          _ = f.1 := h'
          _ < f.2 := hflt
          _ = e.1 := h.symm
      exact lt_irrefl _ hbad
    · intro h
      have h' : e.1 = f.2 := by rw [← heq', h, hfq]
      have hbad : e.1 < e.1 := by
        calc
          e.1 < e.2 := helt
          _ = f.1 := h
          _ < f.2 := hflt
          _ = e.1 := h'.symm
      exact lt_irrefl _ hbad
    · intro h
      exact hne (Prod.ext (by rw [← heq', ← hfq', h]) h)

theorem involutionEdges_relation_iff (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    {i j : ι} (hne : i ≠ j) : matchingRelation (involutionEdges σ) i j ↔ σ i = j := by
  constructor
  · rintro (h | h)
    · exact (Finset.mem_filter.mp h).2.2
    · have hji : σ j = i := (Finset.mem_filter.mp h).2.2
      rw [← hji]
      exact hσ j
  · intro hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hij⟩)
    · apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hgt, ?_⟩
      rw [← hij]
      exact hσ i

theorem involutionEdges_matchingEquiv {M : Finset (ι × ι)}
    (hM : IsMatching Finset.univ M) : involutionEdges (matchingEquiv M hM) = M := by
  ext e
  change (e ∈ Finset.univ.filter (fun f : ι × ι =>
    f.1 < f.2 ∧ matchingEquiv M hM f.1 = f.2)) ↔ e ∈ M
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, matchingEquiv_apply]
  constructor
  · rintro ⟨hlt, heq⟩
    have hrel := matchingPartner_relation_of_ne hM (ne_of_lt hlt) heq
    rcases hrel with h | h
    · exact h
    · exact False.elim (lt_asymm hlt (hM.1 _ h).2.2)
  · intro he
    exact ⟨(hM.1 _ he).2.2, matchingPartner_eq_of_relation hM (Or.inl he)⟩

theorem matchingEquiv_involutionEdges (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) :
    matchingEquiv (involutionEdges σ) (involutionEdges_isMatching σ hσ) = σ := by
  apply Equiv.ext
  intro i
  rw [matchingEquiv_apply]
  by_cases hfix : σ i = i
  · have hnone : ¬∃ j, matchingRelation (involutionEdges σ) i j := by
      rintro ⟨j, hij⟩
      have hne := (involutionEdges_isMatching σ hσ).relation_ne hij
      have heq := (involutionEdges_relation_iff σ hσ hne).mp hij
      exact hne (hfix.symm.trans heq)
    simp [matchingPartner, hnone, hfix]
  · have hrel := (involutionEdges_relation_iff σ hσ (Ne.symm hfix)).mpr rfl
    exact matchingPartner_eq_of_relation (involutionEdges_isMatching σ hσ) hrel

omit [Fintype ι] in
theorem matchingPartner_ne_self_iff {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) (i : ι) :
    matchingPartner M i ≠ i ↔ ∃ j, matchingRelation M i j := by
  constructor
  · intro hne
    by_contra h
    exact hne (by simp [matchingPartner, h])
  · rintro ⟨j, hij⟩ heq
    have hp := matchingPartner_eq_of_relation hM hij
    exact hM.relation_ne hij (heq.symm.trans hp)

omit [Fintype ι] in
theorem matching_endpoints_iff {M : Finset (ι × ι)} (i : ι) :
    i ∈ M.biUnion (fun e => ({e.1, e.2} : Finset ι)) ↔ ∃ j, matchingRelation M i j := by
  constructor
  · intro hi
    obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · refine ⟨e.2, Or.inl ?_⟩
      simpa only [hi, Prod.eta] using he
    · refine ⟨e.1, Or.inr ?_⟩
      simpa only [hi, Prod.eta] using he
  · rintro ⟨j, hij | hji⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, j), hij, by simp⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), hji, by simp⟩

theorem matchingEquiv_support {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) :
    (matchingEquiv M hM).support = M.biUnion (fun e => ({e.1, e.2} : Finset ι)) := by
  ext i
  rw [Equiv.Perm.mem_support, matchingEquiv_apply, matchingPartner_ne_self_iff hM,
    matching_endpoints_iff]

theorem matchingEquiv_support_card {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : (matchingEquiv M hM).support.card = 2 * M.card := by
  rw [matchingEquiv_support hM, Finset.card_biUnion hM.endpoints_pairwiseDisjoint]
  calc
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he =>
      Finset.card_pair (ne_of_lt (hM.1 e he).2.2))
    _ = _ := by simp [mul_comm]

theorem matchingEquiv_fixedPoints_card {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) :
    Fintype.card (Function.fixedPoints (matchingEquiv M hM)) =
      Fintype.card ι - 2 * M.card := by
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, matchingEquiv_support_card hM]

theorem matchingEquiv_sign {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : Equiv.Perm.sign (matchingEquiv M hM) = (-1) ^ M.card := by
  have hp : matchingEquiv M hM ^ 2 = 1 := by
    apply Equiv.ext
    intro i
    change matchingPartner M (matchingPartner M i) = i
    exact matchingPartner_involutive hM i
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp, matchingEquiv_fixedPoints_card hM]
  have hbound : 2 * M.card ≤ Fintype.card ι :=
    (matchingEquiv_support_card hM).symm ▸ Finset.card_le_univ _
  rw [Nat.sub_sub_self hbound]
  congr 1
  omega

/-- Matchings on all vertices are in bijection with involutive permutations. -/
def matchingInvolutionEquiv :
    {M : Finset (ι × ι) // M ∈ matchings Finset.univ} ≃
      {σ : Equiv.Perm ι // Function.Involutive σ} where
  toFun M := ⟨matchingEquiv M.1 ((mem_matchings_iff Finset.univ M.1).mp M.property),
    matchingPartner_involutive ((mem_matchings_iff Finset.univ M.1).mp M.property)⟩
  invFun σ := ⟨involutionEdges σ.1, (mem_matchings_iff Finset.univ (involutionEdges σ.1)).mpr
    (involutionEdges_isMatching σ.1 σ.property)⟩
  left_inv M := Subtype.ext (involutionEdges_matchingEquiv
    ((mem_matchings_iff Finset.univ M.1).mp M.property))
  right_inv σ := Subtype.ext (matchingEquiv_involutionEdges σ.1 σ.property)

end EllipticLaw
