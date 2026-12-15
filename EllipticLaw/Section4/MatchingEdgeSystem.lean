module

public import EllipticLaw.Section4.MonomerEdgeUpdates

/-! # Finite edge systems for successive binary contractions -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [LinearOrder ι] [DecidableEq κ]

def edgeSystemProfile (S : Profile ι) (l r : κ → ι) (w : κ → ℝ) (E : Finset κ) : Profile ι :=
  fun u v => S u v + ∑ e ∈ E, if (u = l e ∧ v = r e) ∨ (u = r e ∧ v = l e) then w e else 0

def edgeSystemMonomer (m : ι → ℝ) (l r : κ → ι) (w y z : κ → ℝ) (E : Finset κ) : ι → ℝ :=
  fun u => m u + ∑ e ∈ E, ((if u = l e then w e * y e else 0) + (if u = r e then z e else 0))

theorem edgeSystemProfile_empty (S : Profile ι) (l r : κ → ι) (w : κ → ℝ) :
    edgeSystemProfile S l r w ∅ = S := by ext u v; simp [edgeSystemProfile]

theorem edgeSystemMonomer_empty (m : ι → ℝ) (l r : κ → ι) (w y z : κ → ℝ) :
    edgeSystemMonomer m l r w y z ∅ = m := by ext u; simp [edgeSystemMonomer]

theorem edgeSystemProfile_insert (S : Profile ι) (l r : κ → ι) (w : κ → ℝ)
    (E : Finset κ) (e : κ) (he : e ∉ E) :
    edgeSystemProfile S l r w (insert e E) =
      edgeSystemProfile (addMatchingEdge S (l e) (r e) (w e)) l r w E := by
  ext u v
  simp [edgeSystemProfile, addMatchingEdge, Finset.sum_insert he, add_assoc]

theorem edgeSystemMonomer_nonneg (m : ι → ℝ) (l r : κ → ι) (w y z : κ → ℝ)
    (E : Finset κ) (hm : ∀ u, 0 ≤ m u) (hw : ∀ e ∈ E, 0 ≤ w e)
    (hy : ∀ e, 0 < y e) (hz : ∀ e, 0 < z e) :
    ∀ u, 0 ≤ edgeSystemMonomer m l r w y z E u := by
  intro u
  apply add_nonneg (hm u)
  apply Finset.sum_nonneg
  intro e he
  have hwE := hw e he
  have hyE := hy e
  have hzE := hz e
  apply add_nonneg
  · split_ifs <;> positivity
  · split_ifs <;> positivity

theorem edgeSystemMonomer_update_outside (m : ι → ℝ) (l r : κ → ι) (w y z : κ → ℝ)
    (E : Finset κ) (e : κ) (he : e ∉ E) (a b : ℝ) :
    edgeSystemMonomer m l r w (Function.update y e a) (Function.update z e b) E =
      edgeSystemMonomer m l r w y z E := by
  ext u
  apply congrArg (m u + ·)
  apply Finset.sum_congr rfl
  intro k hk
  have hke : k ≠ e := fun h => he (h ▸ hk)
  simp [Function.update_of_ne hke]

theorem edgeSystemMonomer_insert_update (m : ι → ℝ) (l r : κ → ι) (w y z : κ → ℝ)
    (E : Finset κ) (e : κ) (he : e ∉ E) (a b : ℝ) :
    edgeSystemMonomer m l r w (Function.update y e a) (Function.update z e b) (insert e E) =
      addMonomerActivity (addMonomerActivity (edgeSystemMonomer m l r w y z E) (l e) (w e * a)) (r e) b := by
  have hOld := congrFun (edgeSystemMonomer_update_outside m l r w y z E e he a b)
  ext u
  simp only [addMonomerActivity_apply]
  simp only [edgeSystemMonomer, Finset.sum_insert he, Function.update_self] at hOld ⊢
  specialize hOld u
  linarith

theorem addMatchingEdge_nonneg (S : Profile ι) (hS : ∀ u v, 0 ≤ S u v)
    (i j : ι) {w : ℝ} (hw : 0 ≤ w) : ∀ u v, 0 ≤ addMatchingEdge S i j w u v := by
  intro u v
  have hSuv := hS u v
  unfold addMatchingEdge
  split_ifs <;> positivity

theorem addMatchingEdge_bipartite (S : Profile ι) (color : ι → Bool)
    (hBi : ∀ u v, color u = color v → S u v = 0)
    (i j : ι) (hColor : color i ≠ color j) (w : ℝ) :
    ∀ u v, color u = color v → addMatchingEdge S i j w u v = 0 := by
  intro u v h
  have hNot : ¬((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hColor h
    · exact hColor h.symm
  simp [addMatchingEdge, hBi u v h, hNot]

theorem edge_logsum_update_outside (q y z : κ → ℝ) (E : Finset κ) (e : κ)
    (he : e ∉ E) (a b : ℝ) :
    (∑ k ∈ E, q k * (Real.log (Function.update y e a k) + Real.log (Function.update z e b k))) =
      ∑ k ∈ E, q k * (Real.log (y k) + Real.log (z k)) := by
  apply Finset.sum_congr rfl
  intro k hk
  have hke : k ≠ e := fun h => he (h ▸ hk)
  simp [Function.update_of_ne hke]

end EllipticLaw.Section4
