module

public import EllipticLaw.Matching

/-!
# Matching polynomials on an induced vertex subset

The complement in Appendix A.1 can be viewed either as an ambient finite subset
or as its own finite ordered type. This file proves that these representations
give the same matchings and the same polynomial.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

variable {ι : Type*} [LinearOrder ι]

def subtypeEdgeEmbedding (J : Finset ι) :
    ({i // i ∈ J} × {i // i ∈ J}) ↪ (ι × ι) :=
  (Function.Embedding.subtype (fun i => i ∈ J)).prodMap
    (Function.Embedding.subtype (fun i => i ∈ J))

theorem matching_subtype_map_iff (J : Finset ι)
    (M : Finset ({i // i ∈ J} × {i // i ∈ J})) :
    IsMatching Finset.univ M ↔ IsMatching J (M.map (subtypeEdgeEmbedding J)) := by
  constructor
  · intro hM
    constructor
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact ⟨e'.1.property, e'.2.property, (hM.1 e' he').2.2⟩
    · intro e he f hf hne
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf
      have hne' : e' ≠ f' := fun h => hne (congrArg (subtypeEdgeEmbedding J) h)
      have h := hM.2 e' he' f' hf' hne'
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fun heq => h.1 (Subtype.ext heq)
      · exact fun heq => h.2.1 (Subtype.ext heq)
      · exact fun heq => h.2.2.1 (Subtype.ext heq)
      · exact fun heq => h.2.2.2 (Subtype.ext heq)
  · intro hM
    constructor
    · intro e he
      have h := hM.1 _ (Finset.mem_map_of_mem (subtypeEdgeEmbedding J) he)
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, h.2.2⟩
    · intro e he f hf hne
      have hne' : subtypeEdgeEmbedding J e ≠ subtypeEdgeEmbedding J f :=
        fun h => hne ((subtypeEdgeEmbedding J).injective h)
      have h := hM.2 _ (Finset.mem_map_of_mem (subtypeEdgeEmbedding J) he)
        _ (Finset.mem_map_of_mem (subtypeEdgeEmbedding J) hf) hne'
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact fun heq => h.1 (congrArg Subtype.val heq)
      · exact fun heq => h.2.1 (congrArg Subtype.val heq)
      · exact fun heq => h.2.2.1 (congrArg Subtype.val heq)
      · exact fun heq => h.2.2.2 (congrArg Subtype.val heq)

def matchingSubtypePreimage (J : Finset ι) (M : Finset (ι × ι)) :
    Finset ({i // i ∈ J} × {i // i ∈ J}) :=
  M.preimage (subtypeEdgeEmbedding J) (subtypeEdgeEmbedding J).injective.injOn

theorem map_matchingSubtypePreimage {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) :
    (matchingSubtypePreimage J M).map (subtypeEdgeEmbedding J) = M := by
  ext e
  constructor
  · intro he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_preimage.mp he'
  · intro he
    have h := hM.1 e he
    let e' : {i // i ∈ J} × {i // i ∈ J} := (⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩)
    exact Finset.mem_map.mpr ⟨e', Finset.mem_preimage.mpr he, rfl⟩

theorem matchingSubtypePreimage_isMatching {J : Finset ι} {M : Finset (ι × ι)}
    (hM : IsMatching J M) : IsMatching Finset.univ (matchingSubtypePreimage J M) := by
  apply (matching_subtype_map_iff J _).mpr
  rw [map_matchingSubtypePreimage hM]
  exact hM

def matchingSubtypeEquiv (J : Finset ι) :
    {M : Finset ({i // i ∈ J} × {i // i ∈ J}) // M ∈ matchings Finset.univ} ≃
      {M : Finset (ι × ι) // M ∈ matchings J} where
  toFun M := ⟨M.1.map (subtypeEdgeEmbedding J),
    (mem_matchings_iff _ _).mpr ((matching_subtype_map_iff J M.1).mp
      ((mem_matchings_iff _ _).mp M.property))⟩
  invFun M := ⟨matchingSubtypePreimage J M.1,
    (mem_matchings_iff _ _).mpr (matchingSubtypePreimage_isMatching
      ((mem_matchings_iff _ _).mp M.property))⟩
  left_inv M := by
    apply Subtype.ext
    exact Finset.preimage_map (subtypeEdgeEmbedding J) M.1
  right_inv M := Subtype.ext (map_matchingSubtypePreimage ((mem_matchings_iff _ _).mp M.property))

/-- The induced matching polynomial agrees with the ambient-subset polynomial. -/
theorem matchingPolynomial_subtype (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingPolynomial (fun i j : {i // i ∈ J} => S i j) τ Finset.univ =
      matchingPolynomial S τ J := by
  classical
  let F (M : Finset ({i // i ∈ J} × {i // i ∈ J})) : Polynomial ℂ :=
    C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (J.card - 2 * M.card)
  let G (M : Finset (ι × ι)) : Polynomial ℂ :=
    C ((-τ) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * X ^ (J.card - 2 * M.card)
  have hterm (M : Finset ({i // i ∈ J} × {i // i ∈ J})) :
      F M = G (M.map (subtypeEdgeEmbedding J)) := by
    dsimp [F, G]
    rw [Finset.card_map, Finset.prod_map]
    rfl
  have hleft : matchingPolynomial (fun i j : {i // i ∈ J} => S i j) τ Finset.univ =
      ∑ M : {M : Finset ({i // i ∈ J} × {i // i ∈ J}) // M ∈ matchings Finset.univ}, F M.1 := by
    unfold matchingPolynomial
    simp only [Finset.card_univ, Fintype.card_coe]
    exact Finset.sum_subtype _ (fun _ => Iff.rfl) _
  have hright : matchingPolynomial S τ J =
      ∑ M : {M : Finset (ι × ι) // M ∈ matchings J}, G M.1 :=
    Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [hleft, hright]
  calc
    _ = ∑ M : {M : Finset ({i // i ∈ J} × {i // i ∈ J}) // M ∈ matchings Finset.univ},
        G (M.1.map (subtypeEdgeEmbedding J)) := by
      apply Finset.sum_congr rfl
      intro M _
      exact hterm M.1
    _ = _ := (matchingSubtypeEquiv J).sum_comp (fun M => G M.1)

theorem matchingPolynomial_subtype_pred (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (p : ι → Prop) [DecidablePred p] [Fintype {i // p i}]
    (hp : ∀ i, i ∈ J ↔ p i) :
    matchingPolynomial (fun i j : {i // p i} => S i j) τ Finset.univ =
      matchingPolynomial S τ J := by
  classical
  obtain rfl : p = (· ∈ J) := by
    funext i
    exact propext (hp i).symm
  have hinst : ‹Fintype {i // i ∈ J}› = Finset.Subtype.fintype J := Subsingleton.elim _ _
  cases hinst
  exact matchingPolynomial_subtype S τ J

theorem matchingPolynomial_subtype_compl [Fintype ι]
    (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    matchingPolynomial (fun i j : {i // i ∉ J} => S i j) τ Finset.univ =
      matchingPolynomial S τ Jᶜ := by
  classical
  exact matchingPolynomial_subtype_pred S τ Jᶜ (fun i => i ∉ J)
    (fun _ => Finset.mem_compl)

end EllipticLaw
