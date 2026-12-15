module

public import EllipticLaw.Appendix.StarFeatureTensors
public import EllipticLaw.Appendix.GroupedSupportFeatures
public import EllipticLaw.Appendix.StarFeatureIndexSums

/-! # Appendix A.3: the independent support groups of a star polynomial -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

inductive StarComponentIndex (ι : Type*) [Fintype ι] [LinearOrder ι] where
  | constant
  | diagonal
  | pair (j : ι)
  | cross (e : OrderedEdge ι)
  deriving Fintype, DecidableEq

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def starComponentSupport (g : StarComponentIndex ι) : Finset (Option ι) :=
  match g with
  | .constant => ∅
  | .diagonal => {none}
  | .pair j => {some j}
  | .cross e => {some e.1.1, some e.1.2}

def starFeatureComponent {d d0 : ℕ} (f : StarFeatureIndex ι d d0) : StarComponentIndex ι :=
  match f with
  | .constant => .constant
  | .diagonal _ => .diagonal
  | .linear j _ => .pair j
  | .within j => .pair j
  | .cross e _ _ => .cross e

theorem starFeatureSupport_eq_component (P : PairLaw) (D : DiagonalLaw)
    (f : StarFeatureIndex ι P.dim D.dim) :
    starFeatureSupport P D f = starComponentSupport (starFeatureComponent f) := by
  cases f <;> rfl

omit [Fintype ι] in
theorem orderedEdge_option_support_injective : Function.Injective
    (fun e : OrderedEdge ι => ({some e.1.1, some e.1.2} : Finset (Option ι))) := by
  intro e f h
  have hs := congrArg (fun s : Finset (Option ι) => (s : Set (Option ι))) h
  simp only [Finset.coe_pair] at hs
  rcases Set.pair_eq_pair_iff.mp hs with hf | hf
  · apply Subtype.ext
    exact Prod.ext (Option.some.inj hf.1) (Option.some.inj hf.2)
  · have h1 := Option.some.inj hf.1
    have h2 := Option.some.inj hf.2
    have he := e.2
    rw [h1, h2] at he
    exact (lt_asymm f.2 he).elim

theorem starComponentSupport_injective : Function.Injective (starComponentSupport (ι := ι)) := by
  intro g h he
  have hc := congrArg Finset.card he
  cases g <;> cases h <;>
    simp_all [starComponentSupport]
  case constant.cross e =>
    have hc' := congrArg Finset.card he
    simp [ne_of_lt e.2] at hc'
  case diagonal.cross e =>
    have hc' := congrArg Finset.card he
    simp [ne_of_lt e.2] at hc'
  case cross.diagonal e =>
    have hc' := congrArg Finset.card he
    simp [ne_of_lt e.2] at hc'
  case pair.cross j e =>
    have hc' := congrArg Finset.card he
    simp [ne_of_lt e.2] at hc'
  case cross.pair e j =>
    have hc' := congrArg Finset.card he
    simp [ne_of_lt e.2] at hc'
  case cross.cross e f =>
    exact orderedEdge_option_support_injective he

end EllipticLaw
