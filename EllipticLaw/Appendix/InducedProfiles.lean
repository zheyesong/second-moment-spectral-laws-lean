module

public import EllipticLaw.Appendix.GoodSubsetRows
public import EllipticLaw.Appendix.TrialMatrixSupport

/-! # Appendix A.2: restriction of profiles and good vertices to a subset -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def inducedProfile (S : Profile ι) (I : Finset ι) : Profile I := fun i j => S i j

omit [Fintype ι] [LinearOrder ι] in
theorem inducedProfile_row_sum (S : Profile ι) (I : Finset ι) (i : I) :
    (∑ j : I, inducedProfile S I i j) = ∑ j ∈ I, S i j :=
  (Finset.sum_subtype I (fun _ => Iff.rfl) (fun j => S i j)).symm

omit [Fintype ι] [LinearOrder ι] in
theorem inducedProfile_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (I : Finset ι) :
    ∀ i j : I, 0 ≤ inducedProfile S I i j := fun i j => hS i j

omit [Fintype ι] [LinearOrder ι] in
theorem inducedProfile_symmetric (S : Profile ι) (hsym : ∀ i j, S i j = S j i) (I : Finset ι) :
    ∀ i j : I, inducedProfile S I i j = inducedProfile S I j i := fun i j => hsym i j

omit [LinearOrder ι] in
theorem inducedProfile_col_le_one (S : Profile ι) (hS : SymmetricStochastic S) (I : Finset ι) :
    ∀ j : I, ∑ i : I, inducedProfile S I i j ≤ 1 := by
  intro j
  calc
    _ = ∑ i : I, inducedProfile S I j i := Finset.sum_congr rfl (fun i _ => hS.symmetric i j)
    _ = ∑ i ∈ I, S j i := inducedProfile_row_sum S I j
    _ ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg (fun i => hS.nonneg j i)).trans_eq (hS.row_sum j)

def inducedGoodRows (S : Profile ι) (p δ : ℝ) (I : Finset ι) : Finset I :=
  Finset.univ.filter (fun i : I => i.val ∈ goodRowsForSubset S p δ I)

theorem mem_inducedGoodRows (S : Profile ι) (p δ : ℝ) (I : Finset ι) (i : I) :
    i ∈ inducedGoodRows S p δ I ↔ i.val ∈ goodRowsForSubset S p δ I := by
  simp [inducedGoodRows]

theorem inducedGoodRows_bad_card (S : Profile ι) (p δ : ℝ) (I : Finset ι) :
    ((inducedGoodRows S p δ I)ᶜ.card) ≤ (goodRowsForSubset S p δ I)ᶜ.card := by
  classical
  let e : I ↪ ι := Function.Embedding.subtype _
  have hs : ((inducedGoodRows S p δ I)ᶜ.map e) ⊆ (goodRowsForSubset S p δ I)ᶜ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have hn := Finset.mem_compl.mp hj
    exact Finset.mem_compl.mpr (fun h => hn ((mem_inducedGoodRows S p δ I j).mpr h))
  have h := Finset.card_le_card hs
  simpa only [Finset.card_map] using h

theorem induced_good_row_lower (S : Profile ι) (p δ : ℝ) (I : Finset ι) (i : I)
    (hi : i ∈ inducedGoodRows S p δ I) : p - δ ≤ ∑ j : I, inducedProfile S I i j := by
  rw [inducedProfile_row_sum]
  exact good_row_lower S p δ I i ((mem_inducedGoodRows S p δ I i).mp hi)

theorem induced_good_row_upper (S : Profile ι) (p δ : ℝ) (I : Finset ι) (i : I)
    (hi : i ∈ inducedGoodRows S p δ I) : (∑ j : I, inducedProfile S I i j) ≤ p + δ := by
  rw [inducedProfile_row_sum]
  exact good_row_upper S p δ I i ((mem_inducedGoodRows S p δ I i).mp hi)

end EllipticLaw
