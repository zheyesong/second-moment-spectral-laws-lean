module

public import EllipticLaw.Appendix.GoodSubsetCount

/-! # Appendix A.2: deterministic row information on every good subset -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

def goodRowsForSubset (S : Profile ι) (p δ : ℝ) (J : Finset ι) : Finset ι :=
  Finset.univ.filter (fun i => |(∑ j ∈ J, S i j) - p| < δ)

omit [DecidableEq ι] in
theorem mem_goodRowsForSubset (S : Profile ι) (p δ : ℝ) (J : Finset ι) (i : ι) :
    i ∈ goodRowsForSubset S p δ J ↔ |(∑ j ∈ J, S i j) - p| < δ := by
  simp [goodRowsForSubset]

theorem badRowFraction_eq_bad_card (S : Profile ι) (p : unitInterval) (δ : ℝ) (ω : ι → Bool) :
    badRowFraction S p δ ω = ((goodRowsForSubset S p δ (sampledSubset ω))ᶜ.card : ℝ) / Fintype.card ι := by
  unfold badRowFraction
  rw [finiteEventCount_eq_card]
  have he : finiteEventSet (fun i ω => δ ≤ |(∑ j ∈ sampledSubset ω, S i j) - (p : ℝ)|) ω =
      (goodRowsForSubset S p δ (sampledSubset ω))ᶜ := by
    ext i
    simp [finiteEventSet, goodRowsForSubset, not_lt]
  rw [he]

theorem goodSubsetFamily_properties [Nonempty ι] (S : Profile ι) (p : unitInterval) (δ β : ℝ)
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    |(J.card : ℝ) / Fintype.card ι - (p : ℝ)| < δ ∧
      ((goodRowsForSubset S p δ J)ᶜ.card : ℝ) < β * Fintype.card ι := by
  classical
  obtain ⟨ω, hω, he⟩ := Finset.mem_image.mp hJ
  have hgood : ω ∈ goodSample S p δ β := (Finset.mem_filter.mp hω).2
  change sampledSubset ω = J at he
  subst J
  constructor
  · exact hgood.2
  · have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h := hgood.1
    rw [badRowFraction_eq_bad_card] at h
    exact (div_lt_iff₀ hn).mp h

theorem goodRows_complement (S : Profile ι) (hS : SymmetricStochastic S)
    (p δ : ℝ) (J : Finset ι) :
    goodRowsForSubset S (1 - p) δ Jᶜ = goodRowsForSubset S p δ J := by
  ext i
  rw [mem_goodRowsForSubset, mem_goodRowsForSubset]
  have hs := Finset.sum_add_sum_compl J (fun j => S i j)
  rw [hS.row_sum i] at hs
  have he : (∑ j ∈ Jᶜ, S i j) - (1 - p) = -((∑ j ∈ J, S i j) - p) := by linarith
  rw [he, abs_neg]

omit [DecidableEq ι] in
theorem good_row_lower (S : Profile ι) (p δ : ℝ) (J : Finset ι) (i : ι)
    (hi : i ∈ goodRowsForSubset S p δ J) : p - δ ≤ ∑ j ∈ J, S i j := by
  have h := (abs_lt.mp ((mem_goodRowsForSubset S p δ J i).mp hi)).1
  linarith

omit [DecidableEq ι] in
theorem good_row_upper (S : Profile ι) (p δ : ℝ) (J : Finset ι) (i : ι)
    (hi : i ∈ goodRowsForSubset S p δ J) : (∑ j ∈ J, S i j) ≤ p + δ := by
  have h := (abs_lt.mp ((mem_goodRowsForSubset S p δ J i).mp hi)).2
  linarith

end EllipticLaw
