module

public import EllipticLaw.Section4.MatchingEdgeSystem

/-! # Iterating binary entropy contractions over a finite bipartite edge system -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Each selector pair can be contracted with exactly its binary entropy cost.
This is a finite induction; no stability-preserver or permanent inequality is assumed. -/
theorem matching_entropy_contractions {ι κ : Type*} [LinearOrder ι] [DecidableEq κ]
    (l r : κ → ι) (w q : κ → ℝ) (m : ι → ℝ) (hm : ∀ u, 0 ≤ m u)
    (J : Finset ι) (color : ι → Bool) (E : Finset κ)
    (S : Profile ι) (hsym : ∀ u v, S u v = S v u) (hS : ∀ u v, 0 ≤ S u v)
    (hBi : ∀ u v, color u = color v → S u v = 0)
    (hl : ∀ e ∈ E, l e ∈ J) (hr : ∀ e ∈ E, r e ∈ J)
    (hColor : ∀ e ∈ E, color (l e) ≠ color (r e))
    (hw : ∀ e ∈ E, 0 ≤ w e) (hq0 : ∀ e ∈ E, 0 ≤ q e) (hq1 : ∀ e ∈ E, q e ≤ 1)
    (L : ℝ)
    (hLower : ∀ y : κ → ℝ, (∀ e, 0 < y e) → ∀ z : κ → ℝ, (∀ e, 0 < z e) →
      Real.exp (L + ∑ e ∈ E, q e * (Real.log (y e) + Real.log (z e))) ≤
        monomerMatchingPartition S (edgeSystemMonomer m l r w y z E) J) :
    Real.exp (L - ∑ e ∈ E, binaryEntropy (q e)) ≤
      monomerMatchingPartition (edgeSystemProfile S l r w E) m J := by
  induction E using Finset.induction_on generalizing S L with
  | empty =>
    simpa only [Finset.sum_empty, add_zero, sub_zero, edgeSystemMonomer_empty,
      edgeSystemProfile_empty] using hLower (fun _ => 1) (by simp) (fun _ => 1) (by simp)
  | @insert e E he ih =>
    have hMem : e ∈ insert e E := Finset.mem_insert_self e E
    have hSub : ∀ k ∈ E, k ∈ insert e E := fun k hk => Finset.mem_insert_of_mem hk
    have hLower' : ∀ y : κ → ℝ, (∀ k, 0 < y k) → ∀ z : κ → ℝ, (∀ k, 0 < z k) →
        Real.exp ((L - binaryEntropy (q e)) + ∑ k ∈ E, q k * (Real.log (y k) + Real.log (z k))) ≤
          monomerMatchingPartition (addMatchingEdge S (l e) (r e) (w e))
            (edgeSystemMonomer m l r w y z E) J := by
      intro y hy z hz
      have hmE := edgeSystemMonomer_nonneg m l r w y z E hm (fun k hk => hw k (hSub k hk)) hy hz
      have hStep := bipartite_monomer_entropy_contraction S hsym hS color hBi
        (edgeSystemMonomer m l r w y z E) hmE J (l e) (r e)
        (hl e hMem) (hr e hMem) (hColor e hMem) (hw e hMem) (hq0 e hMem) (hq1 e hMem)
        (L := L + ∑ k ∈ E, q k * (Real.log (y k) + Real.log (z k))) (by
          intro a ha b hb
          have hy' : ∀ k, 0 < Function.update y e a k := by
            intro k; by_cases hk : k = e <;> simp [hk, hy, ha]
          have hz' : ∀ k, 0 < Function.update z e b k := by
            intro k; by_cases hk : k = e <;> simp [hk, hz, hb]
          have h := hLower (Function.update y e a) hy' (Function.update z e b) hz'
          rw [Finset.sum_insert he, Function.update_self, Function.update_self,
            edge_logsum_update_outside q y z E e he a b,
            edgeSystemMonomer_insert_update m l r w y z E e he a b] at h
          convert h using 1 <;> congr 1 <;> ring)
      convert hStep using 1 <;> congr 1 <;> ring
    have hFinal := ih (addMatchingEdge S (l e) (r e) (w e))
      (addMatchingEdge_symmetric S hsym (l e) (r e) (w e))
      (addMatchingEdge_nonneg S hS (l e) (r e) (hw e hMem))
      (addMatchingEdge_bipartite S color hBi (l e) (r e) (hColor e hMem) (w e))
      (fun k hk => hl k (hSub k hk)) (fun k hk => hr k (hSub k hk))
      (fun k hk => hColor k (hSub k hk)) (fun k hk => hw k (hSub k hk))
      (fun k hk => hq0 k (hSub k hk)) (fun k hk => hq1 k (hSub k hk))
      (L - binaryEntropy (q e)) hLower'
    rw [edgeSystemProfile_insert S l r w E e he, Finset.sum_insert he]
    convert hFinal using 1 <;> congr 1 <;> ring

end EllipticLaw.Section4
