module

public import EllipticLaw.Matching
public import Mathlib.Data.Fintype.Powerset

/-! # Logarithmic lower bounds from exponentially many retained positive terms -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem retained_sum_log_lower {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (F : Finset κ) (hF : F.Nonempty) (b : ℝ)
    (hRetain : ∀ k ∈ F, 0 < w k ∧ b ≤ Real.log (w k)) :
    Real.log (F.card:ℝ)+b ≤ Real.log (∑ k, w k) := by
  have hCard : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hSum : (F.card:ℝ)*Real.exp b ≤ ∑ k, w k := by
    calc
      _ = ∑ _k ∈ F, Real.exp b := by simp
      _ ≤ ∑ k ∈ F, w k := Finset.sum_le_sum (fun k hk => by
        rw [← Real.exp_log (hRetain k hk).1]
        exact Real.exp_le_exp.mpr (hRetain k hk).2)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hw
  have hPos : 0 < (F.card:ℝ)*Real.exp b := mul_pos hCard (Real.exp_pos b)
  have hh := Real.log_le_log hPos hSum
  rwa [Real.log_mul hCard.ne' (Real.exp_ne_zero b),Real.log_exp] at hh

theorem matchingPartition_reindex_complement {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (τ z : ℂ) :
    matchingPartition S τ z = ∑ J : Finset ι, permanentOn S Jᶜ*‖(matchingPolynomial S τ J).eval z‖^2 := by
  classical
  unfold matchingPartition
  rw [Finset.powerset_univ]
  let e : Finset ι ≃ Finset ι :=
    {toFun := fun I => Iᶜ, invFun := fun I => Iᶜ, left_inv := compl_compl, right_inv := compl_compl}
  have he (I : Finset ι) : e I = Iᶜ := rfl
  have hEq := e.sum_comp
    (fun I : Finset ι => permanentOn S I*‖(matchingPolynomial S τ (Finset.univ\I)).eval z‖^2)
  have hcomp (I : Finset ι) : Finset.univ\I = Iᶜ := by ext i; simp
  simp_rw [he,hcomp,compl_compl] at hEq
  exact hEq.symm

end EllipticLaw
