module

public import EllipticLaw.Appendix.PairCoefficientBounds

/-! # A fixed bounded lift onto a finite-dimensional coefficient range -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem finiteDimensional_range_lift_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ LinearMap.range f, ∃ x : E,
      f x = y ∧ ‖x‖ ≤ K*‖y‖ := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let G := g.toContinuousLinearMap
  refine ⟨‖G‖+1,by positivity,?_⟩
  intro y hy
  refine ⟨g ⟨y,hy⟩,?_,?_⟩
  · have hh := LinearMap.congr_fun hg (⟨y,hy⟩ : LinearMap.range f)
    exact congrArg Subtype.val hh
  · have hh := G.le_opNorm (⟨y,hy⟩ : LinearMap.range f)
    change ‖g ⟨y,hy⟩‖ ≤ ‖G‖*‖y‖ at hh
    nlinarith [norm_nonneg y]

theorem finite_real_norm_square_le_sum {κ : Type*} [Fintype κ] (a : κ → ℝ) :
    ‖a‖^2 ≤ ∑ k, (a k)^2 := by
  let E := ∑ k, (a k)^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcoord : ∀ k, ‖a k‖ ≤ Real.sqrt E := by
    intro k
    have hh : (a k)^2 ≤ E := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [Real.norm_eq_abs]
    nlinarith [Real.sq_sqrt hE,Real.sqrt_nonneg E,abs_nonneg (a k),sq_abs (a k)]
  have hn := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg E)).mpr hcoord
  nlinarith [Real.sq_sqrt hE,Real.sqrt_nonneg E,norm_nonneg a]

end EllipticLaw
