module

public import EllipticLaw.Section4.QuadrupleComplement
public import EllipticLaw.Section4.PermutationCycleChoices
public import EllipticLaw.Appendix.CycleTraceBounds

/-! # Encoding surviving quadruples by a pair and three colors per cycle -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

abbrev EvenPermutationQuadruples := {p : Fin 4 → Equiv.Perm ι // EvenPermutationQuadruple p}

instance evenPermutationQuadruples_fintype : Fintype (EvenPermutationQuadruples ι) := Fintype.ofFinite _

abbrev PairCycleCode :=
  (p : Equiv.Perm ι × Equiv.Perm ι) × ((p.2⁻¹ * p.1).cycleFactorsFinset → Fin 3)

variable {ι}

def quadruplePair (p : EvenPermutationQuadruples ι) : Equiv.Perm ι × Equiv.Perm ι :=
  (p.1 0, quadrupleComplementPermutation p.1 p.2)

def quadrupleRelative (p : EvenPermutationQuadruples ι) (r : Fin 3) : Equiv.Perm ι :=
  (quadruplePair p).2⁻¹ * p.1 r.succ

theorem quadrupleRelative_isCycleChoice (p : EvenPermutationQuadruples ι) (r : Fin 3) :
    IsCycleChoice ((quadruplePair p).2⁻¹ * (quadruplePair p).1) (quadrupleRelative p r) :=
  relativePermutation_isCycleChoice _ _ _ (fun i => permutation_quadruple_value_choice p.1 p.2 r.succ i)

theorem quadruple_unique_cycle_role (p : EvenPermutationQuadruples ι) {c : Equiv.Perm ι}
    (hc : c ∈ ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset) :
    ∃! r : Fin 3, c ∈ (quadrupleRelative p r).cycleFactorsFinset := by
  let π := (quadruplePair p).1
  let σ := (quadruplePair p).2
  have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  let a := cycleBase c hcyc
  have ha : a ∈ c.support := cycleBase_mem c hcyc
  have hne : π a ≠ σ a := by
    intro he
    have hh := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 a ha
    have hca : c a = a := by
      change c a = σ.symm (π a) at hh
      rw [he, Equiv.symm_apply_apply] at hh
      exact hh
    exact Equiv.Perm.mem_support.mp ha hca
  have hraw : p.1 0 a ≠ otherHalfRow (fun r => p.1 r a) := hne
  obtain ⟨r, hr, hUnique⟩ := even_quadruple_row_one_extra (fun r => p.1 r a) (p.2 a) hraw
  have hmem (s : Fin 3) : c ∈ (quadrupleRelative p s).cycleFactorsFinset ↔ p.1 s.succ a = p.1 0 a :=
    relativePermutation_cycle_member_iff π σ _
      (fun i => permutation_quadruple_value_choice p.1 p.2 s.succ i) hc ha
  exact ⟨r, (hmem r).mpr hr, fun s hs => hUnique s ((hmem s).mp hs)⟩

def quadrupleCycleColor (p : EvenPermutationQuadruples ι)
    (c : ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset) : Fin 3 :=
  Classical.choose (quadruple_unique_cycle_role p c.2)

theorem quadrupleCycleColor_member_iff (p : EvenPermutationQuadruples ι)
    (c : ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset) (r : Fin 3) :
    c.1 ∈ (quadrupleRelative p r).cycleFactorsFinset ↔ r = quadrupleCycleColor p c := by
  have hh := Classical.choose_spec (quadruple_unique_cycle_role p c.2)
  constructor
  · intro hr
    exact hh.2 r hr
  · intro he
    subst r
    exact hh.1

def quadrupleFullColor (p : EvenPermutationQuadruples ι) (c : Equiv.Perm ι) : Fin 3 :=
  if hc : c ∈ ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset then
    quadrupleCycleColor p ⟨c, hc⟩ else 0

theorem quadrupleRelative_factor_iff_color (p : EvenPermutationQuadruples ι)
    (r : Fin 3) (c : Equiv.Perm ι) :
    c ∈ (quadrupleRelative p r).cycleFactorsFinset ↔
      c ∈ ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset ∧ quadrupleFullColor p c = r := by
  classical
  by_cases hc : c ∈ ((quadruplePair p).2⁻¹ * (quadruplePair p).1).cycleFactorsFinset
  · have hm := quadrupleCycleColor_member_iff p ⟨c, hc⟩ r
    constructor
    · intro h
      refine ⟨hc, ?_⟩
      rw [quadrupleFullColor, dif_pos hc]
      exact (hm.mp h).symm
    · rintro ⟨_, h⟩
      rw [quadrupleFullColor, dif_pos hc] at h
      exact hm.mpr h.symm
  · have hn : c ∉ (quadrupleRelative p r).cycleFactorsFinset :=
      fun hm => hc (cycleChoice_factors_subset (quadrupleRelative_isCycleChoice p r) hm)
    simp only [hc, hn, false_and, iff_self]

theorem evenQuadruple_eq_of_pair_color (p q : EvenPermutationQuadruples ι)
    (hPair : quadruplePair p = quadruplePair q) (hColor : quadrupleFullColor p = quadrupleFullColor q) : p = q := by
  have hρ : (quadruplePair p).2⁻¹ * (quadruplePair p).1 =
      (quadruplePair q).2⁻¹ * (quadruplePair q).1 := congrArg (fun p => p.2⁻¹ * p.1) hPair
  have hRel (r : Fin 3) : quadrupleRelative p r = quadrupleRelative q r := by
    apply Equiv.Perm.cycleFactorsFinset_injective
    ext c
    rw [quadrupleRelative_factor_iff_color, quadrupleRelative_factor_iff_color, hρ, hColor]
  have hσ : (quadruplePair p).2 = (quadruplePair q).2 := congrArg Prod.snd hPair
  have hπ : p.1 0 = q.1 0 := congrArg Prod.fst hPair
  apply Subtype.ext
  funext r
  refine Fin.cases hπ (fun s => ?_) r
  have hh := hRel s
  unfold quadrupleRelative at hh
  rw [← hσ] at hh
  exact mul_left_cancel hh

def quadrupleCycleCode (p : EvenPermutationQuadruples ι) : PairCycleCode ι :=
  ⟨quadruplePair p, quadrupleCycleColor p⟩

def pairCycleCodeFullColor (x : PairCycleCode ι) (c : Equiv.Perm ι) : Fin 3 :=
  if hc : c ∈ (x.1.2⁻¹ * x.1.1).cycleFactorsFinset then x.2 ⟨c, hc⟩ else 0

theorem quadrupleCycleCode_injective : Function.Injective (quadrupleCycleCode (ι := ι)) := by
  intro p q he
  apply evenQuadruple_eq_of_pair_color p q (congrArg Sigma.fst he)
  exact congrArg pairCycleCodeFullColor he

end EllipticLaw.Section4
