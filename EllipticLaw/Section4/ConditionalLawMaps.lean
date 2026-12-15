module

public import EllipticLaw.Section4.FiniteConditioning

/-! # Transport and support of actual finite conditional laws -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem FiniteLaw.condition_support [DecidableEq β] (P : FiniteLaw α) (f : α → β) (b : β)
    (hb : 0 < (P.map f).mass b) {a : α} (ha : (P.condition f b).mass a ≠ 0) : f a = b := by
  by_contra h
  apply ha
  rw [P.condition_mass_of_pos f b hb, if_neg h, zero_div]

theorem FiniteLaw.map_condition [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (g : α → β) (h : β → γ) (c : γ) :
    (P.condition (h ∘ g) c).map g = (P.map g).condition h c := by
  have hcomp : ((P.map g).map h).mass c = (P.map (h ∘ g)).mass c := by
    rw [FiniteLaw.map_comp]
  by_cases hc : (P.map (h ∘ g)).mass c = 0
  · rw [P.condition_of_zero _ c hc, (P.map g).condition_of_zero h c (hcomp.trans hc)]
  · have hp : 0 < (P.map (h ∘ g)).mass c :=
      lt_of_le_of_ne ((P.map (h ∘ g)).nonneg c) (Ne.symm hc)
    apply FiniteLaw.ext_mass
    funext b
    rw [(P.map g).condition_mass_of_pos h c (by rwa [hcomp]), hcomp]
    change (∑ a, if g a = b then (P.condition (h ∘ g) c).mass a else 0) = _
    simp_rw [P.condition_mass_of_pos (h ∘ g) c hp]
    by_cases hb : h b = c
    · rw [if_pos hb, FiniteLaw.map_mass P g b, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : g a = b
      · simp only [ha, Function.comp_apply, hb, if_true]
      · simp only [if_neg ha, zero_div]
    · rw [if_neg hb, zero_div]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : g a = b
      · simp only [ha, Function.comp_apply, if_true, if_neg hb, zero_div]
      · simp only [if_neg ha]

theorem FiniteLaw.condition_pair_entropy [DecidableEq β] [DecidableEq γ]
    (P : FiniteLaw α) (f : α → β) (g : α → γ) (c : γ)
    (hc : 0 < (P.map g).mass c) :
    ((P.condition g c).map (fun a => (f a, g a))).entropy =
      ((P.condition g c).map f).entropy := by
  have he := (P.condition g c).map_eq_of_eq_on_support
    (fun a => (f a, g a)) (fun a => (f a, c))
    (fun a ha => by rw [P.condition_support g c hc ha])
  rw [he]
  have hh := ((P.condition g c).map f).entropy_map_of_injective
    (fun b : β => (b, c)) (fun _ _ h => congrArg Prod.fst h)
  simpa only [FiniteLaw.map_comp, Function.comp_def] using! hh

end EllipticLaw.Section4
