module

public import EllipticLaw.Appendix.GoodSubsetRows

/-! # Appendix A.2: mean row deviation on good induced graphs -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

omit [DecidableEq ι] in
theorem subset_row_mem_unitInterval (S : Profile ι) (hS : SymmetricStochastic S)
    (J : Finset ι) (i : ι) : (∑ j ∈ J, S i j) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun j _ => hS.nonneg i j), ?_⟩
  exact (Finset.sum_le_univ_sum_of_nonneg (fun j => hS.nonneg i j)).trans_eq (hS.row_sum i)

omit [DecidableEq ι] in
theorem subset_row_deviation_le_one (S : Profile ι) (hS : SymmetricStochastic S)
    (p : unitInterval) (J : Finset ι) (i : ι) : |(∑ j ∈ J, S i j) - (p : ℝ)| ≤ 1 := by
  have hr := subset_row_mem_unitInterval S hS J i
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2, p.property.1, p.property.2]

theorem total_row_deviation_bound (S : Profile ι) (hS : SymmetricStochastic S)
    (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) (J : Finset ι) :
    (∑ i, |(∑ j ∈ J, S i j) - (p : ℝ)|) ≤
      (Fintype.card ι : ℝ) * δ + ((goodRowsForSubset S p δ J)ᶜ.card : ℝ) := by
  classical
  let G := goodRowsForSubset S p δ J
  have hi (i : ι) : |(∑ j ∈ J, S i j) - (p : ℝ)| ≤ δ + if i ∈ Gᶜ then 1 else 0 := by
    by_cases hg : i ∈ G
    · have h := ((mem_goodRowsForSubset S p δ J i).mp hg).le
      simpa only [Finset.mem_compl, hg, not_true_eq_false, ite_false, add_zero] using h
    · have h := subset_row_deviation_le_one S hS p J i
      simp only [Finset.mem_compl, hg, not_false_eq_true, ite_true]
      linarith
  calc
    _ ≤ ∑ i : ι, (δ + if i ∈ Gᶜ then 1 else 0) := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_ite_mem]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rfl

theorem goodSubset_total_row_deviation [Nonempty ι] (S : Profile ι) (hS : SymmetricStochastic S)
    (p : unitInterval) {δ β : ℝ} (hδ : 0 ≤ δ)
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    (∑ i, |(∑ j ∈ J, S i j) - (p : ℝ)|) ≤ (Fintype.card ι : ℝ) * (δ + β) := by
  have h := total_row_deviation_bound S hS p hδ J
  have hc := (goodSubsetFamily_properties S p δ β J hJ).2
  nlinarith

omit [Fintype ι] in
theorem offDiagonal_induced_deviation (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (p ρ ε : ℝ) (hρ : 0 ≤ ρ) (hdiag : ∀ i, S i i ≤ ε) (J : Finset ι)
    (i : ι) (hi : i ∈ J) :
    |(∑ j ∈ J.erase i, ρ * S i j) - ρ * p| ≤
      ρ * |(∑ j ∈ J, S i j) - p| + ρ * ε := by
  have hs := Finset.sum_erase_add J (fun j => S i j) hi
  rw [← Finset.mul_sum]
  have he : ρ * (∑ j ∈ J.erase i, S i j) - ρ * p =
      ρ * ((∑ j ∈ J, S i j) - p) - ρ * S i i := by nlinarith
  rw [he]
  calc
    _ ≤ |ρ * ((∑ j ∈ J, S i j) - p)| + |ρ * S i i| := abs_sub _ _
    _ = ρ * |(∑ j ∈ J, S i j) - p| + ρ * S i i := by
      rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg (hS i i)]
    _ ≤ _ := by nlinarith [hdiag i]

theorem goodSubset_offDiagonal_total_deviation [Nonempty ι]
    (S : Profile ι) (hS : SymmetricStochastic S) (p : unitInterval)
    {δ β ε ρ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hdiag : ∀ i, S i i ≤ ε) (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    (∑ i ∈ J, |(∑ j ∈ J.erase i, ρ * S i j) - ρ * (p : ℝ)|) ≤
      ρ * (Fintype.card ι : ℝ) * (δ + β + ε) := by
  calc
    _ ≤ ∑ i ∈ J, (ρ * |(∑ j ∈ J, S i j) - (p : ℝ)| + ρ * ε) :=
      Finset.sum_le_sum (fun i hi => offDiagonal_induced_deviation S hS.nonneg p ρ ε hρ hdiag J i hi)
    _ = ρ * (∑ i ∈ J, |(∑ j ∈ J, S i j) - (p : ℝ)|) + (J.card : ℝ) * (ρ * ε) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ ρ * (Fintype.card ι : ℝ) * (δ + β) + (Fintype.card ι : ℝ) * (ρ * ε) := by
      apply add_le_add
      · have h := (Finset.sum_le_univ_sum_of_nonneg (s := J)
          (fun i => abs_nonneg ((∑ j ∈ J, S i j) - (p : ℝ)))).trans
          (goodSubset_total_row_deviation S hS p hδ J hJ)
        exact (mul_le_mul_of_nonneg_left h hρ).trans_eq (by ring)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ J) (mul_nonneg hρ hε)
    _ = _ := by ring

theorem goodSubset_card_lower [Nonempty ι] (S : Profile ι) (p : unitInterval) (δ β : ℝ)
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    ((p : ℝ) - δ) * (Fintype.card ι : ℝ) ≤ (J.card : ℝ) := by
  have h := (abs_lt.mp (goodSubsetFamily_properties S p δ β J hJ).1).1
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hn).mp
  linarith

theorem goodSubset_offDiagonal_mean_deviation [Nonempty ι]
    (S : Profile ι) (hS : SymmetricStochastic S) (p : unitInterval)
    {δ β ε ρ : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hpδ : δ < (p : ℝ)) (hdiag : ∀ i, S i i ≤ ε)
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    (∑ i ∈ J, |(∑ j ∈ J.erase i, ρ * S i j) - ρ * (p : ℝ)|) / (J.card : ℝ) ≤
      ρ * (δ + β + ε) / ((p : ℝ) - δ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (p : ℝ) - δ := sub_pos.mpr hpδ
  have hs := goodSubset_card_lower S p δ β J hJ
  have hj : (0 : ℝ) < J.card := (mul_pos hp hn).trans_le hs
  have ht := goodSubset_offDiagonal_total_deviation S hS p hδ hε hρ hdiag J hJ
  apply (div_le_div_iff₀ hj hp).mpr
  calc
    _ ≤ (ρ * (Fintype.card ι : ℝ) * (δ + β + ε)) * ((p : ℝ) - δ) :=
      mul_le_mul_of_nonneg_right ht hp.le
    _ = (ρ * (δ + β + ε)) * (((p : ℝ) - δ) * (Fintype.card ι : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hρ (by linarith))

end EllipticLaw
