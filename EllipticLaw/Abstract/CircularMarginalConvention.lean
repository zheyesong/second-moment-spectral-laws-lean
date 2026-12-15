module

public import EllipticLaw.Abstract.CircularFreenessEquivalence

/-! # Circular marginal laws do not depend on the indexing set

Injective relabeling preserves the independently defined circular Wick count.
Consequently each marginal is the same fixed one-variable law on Unit.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {κ μ : Type*} [DecidableEq κ] [DecidableEq μ]

theorem circularWickCount_injective_relabel (f : κ → μ) (hf : Function.Injective f)
    (W : List (κ × Bool)) :
    circularWickCount (W.map (fun a => (f a.1, a.2))) = circularWickCount W := by
  let g : κ × Bool → μ × Bool := fun a => (f a.1, a.2)
  have hg : Function.Injective g := by
    intro a b h
    have hfst : f a.1 = f b.1 := congrArg (fun p : μ × Bool => p.1) h
    have hsnd : a.2 = b.2 := congrArg (fun p : μ × Bool => p.2) h
    exact Prod.ext (hf hfst) hsnd
  have hflip (a : κ × Bool) : flipFockLetter (g a) = g (flipFockLetter a) := rfl
  have main : ∀ n : ℕ, ∀ W : List (κ × Bool), W.length = n →
      circularWickCount (W.map g) = circularWickCount W := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hlen
      cases W with
      | nil => simp only [List.map_nil, circularWickCount_nil]
      | cons a W =>
        simp only [List.map_cons, circularWickCount_cons, List.length_map,
          List.get_eq_getElem, List.getElem_map, ← List.map_take, ← List.map_drop, hflip]
        apply Fintype.sum_equiv (finCongr (by simp : (W.map g).length = W.length))
        intro k
        simp only [hg.eq_iff, finCongr_apply, Fin.coe_cast]
        split_ifs
        · rw [ih _ (by simp only [List.length_cons] at hlen; simp only [List.length_take]; omega)
            (W.take k.val) rfl,
            ih _ (by simp only [List.length_cons] at hlen; simp only [List.length_drop]; omega)
            (W.drop (k.val + 1)) rfl]
        · rfl
  exact main W.length W rfl

def HasStandardCircularStarLaw {A : Type*} [CStarAlgebra A] (φ : A →L[ℂ] ℂ) (X : A) : Prop :=
  ∀ W : List Bool, φ (wordEval (starLetter X) W) =
    (circularWickCount (W.map (fun b => ((), b))) : ℂ)

theorem circularMarginals_iff_standardStarLaws {A : Type*} [CStarAlgebra A]
    (φ : A →L[ℂ] ℂ) (c : κ → A) :
    HasCircularMarginals φ c ↔ ∀ k, HasStandardCircularStarLaw φ (c k) := by
  have hcount (k : κ) (W : List Bool) :
      circularWickCount (W.map (fun b => (k, b))) =
        circularWickCount (W.map (fun b => ((), b))) := by
    have h := circularWickCount_injective_relabel (fun _ : Unit => k)
      (fun _ _ _ => Subsingleton.elim _ _) (W.map (fun b => ((), b)))
    simpa only [List.map_map, Function.comp_def] using h
  unfold HasCircularMarginals HasStandardCircularStarLaw
  simp_rw [hcount]

theorem freelyIndependent_standardCircularStarLaws_jointLaw {A : Type*} [CStarAlgebra A]
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (S : κ → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap S)
    (c : κ → A) (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (hm : ∀ k, HasStandardCircularStarLaw φ (c k)) : HasStandardCircularJointLaw φ c :=
  freelyIndependent_circularMarginals_jointLaw φ hφ S hFree c hc hcstar
    ((circularMarginals_iff_standardStarLaws φ c).mpr hm)

theorem circularJointLaw_iff_free_standardStarLaws {A : Type*} [CStarAlgebra A]
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (c : κ → A) :
    HasStandardCircularJointLaw φ c ↔ (∀ k, HasStandardCircularStarLaw φ (c k)) ∧
      FreelyIndependentSubalgebras φ.toLinearMap
        (fun i => (generatorPolynomialAlgebra (c i)).topologicalClosure) := by
  rw [circularJointLaw_iff_free_circularMarginals φ hφ c,
    circularMarginals_iff_standardStarLaws]

end EllipticLaw.Abstract
