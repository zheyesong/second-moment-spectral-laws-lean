module

public import EllipticLaw.Appendix.ReciprocalRootFactors

/-! # Vertex-deleted reciprocal polynomials equal marked root cofactors -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

theorem matchingReciprocalPolynomial_vertex_root_cofactors (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (∑ i ∈ J, matchingReciprocalPolynomial S τ (J.erase i)) =
      ((matchingPolynomial S τ J).roots.map
        (fun w => reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w))).sum := by
  classical
  let R := polynomialReflectAddHom (J.card - 1)
  have hraw : (∑ i ∈ J, matchingPolynomial S τ (J.erase i)) =
      ((matchingPolynomial S τ J).roots.map
        (fun w => rootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w))).sum := by
    rw [← matchingPolynomial_derivative]
    exact matchingPolynomial_derivative_root_cofactors S τ J
  have hh := congrArg R hraw
  rw [map_sum, map_multiset_sum] at hh
  simp only [Multiset.map_map, Function.comp_def] at hh
  have hleft (i : ι) (hi : i ∈ J) : matchingReciprocalPolynomial S τ (J.erase i) =
      R (matchingPolynomial S τ (J.erase i)) := by
    have hd : (matchingPolynomial S τ (J.erase i)).natDegree = J.card - 1 := by
      rw [matchingPolynomial_natDegree, Finset.card_erase_of_mem hi]
    rw [matchingReciprocalPolynomial_eq_reverse, Polynomial.reverse, hd]
    rfl
  have hright (w : ℂ) (hw : w ∈ (matchingPolynomial S τ J).roots) :
      R (rootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w)) =
        reciprocalRootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w) := by
    have hd : (rootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w)).natDegree =
        J.card - 1 := by
      rw [rootFactorPolynomial_natDegree, Multiset.card_erase_of_mem hw, matchingPolynomial_roots_card]
      exact Nat.pred_eq_sub_one
    change Polynomial.reflect (J.card - 1) _ = _
    rw [← hd]
    exact rootFactorPolynomial_reverse _
  calc
    _ = ∑ i ∈ J, R (matchingPolynomial S τ (J.erase i)) := Finset.sum_congr rfl hleft
    _ = ((matchingPolynomial S τ J).roots.map
        (fun w => R (rootFactorPolynomial ((matchingPolynomial S τ J).roots.erase w)))).sum := hh
    _ = _ := congrArg Multiset.sum (Multiset.map_congr rfl hright)

end EllipticLaw
