module

public import EllipticLaw.Abstract.FreeMarginalUniqueness
public import EllipticLaw.Abstract.JointLawAmplification

/-! # From free marginal star laws to the complete joint star law -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def letterBlock {κ : Type*} (a : κ × Bool) : PolynomialBlock κ := (a.1, [(1, [a.2])])

variable {κ A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem blockProduct_letterBlocks (c : κ → A) (W : List (κ × Bool)) :
    blockProduct c (W.map letterBlock) = circularStarWord c W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    change blockEval c (letterBlock a) * blockProduct c (W.map letterBlock) = _
    rw [ih]
    simp [blockEval, letterBlock, wordPolynomialEval, wordEval, circularStarWord]

theorem free_sameMarginalStarMoments_sameJointStarMoments
    (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (S : κ → Subalgebra ℂ A) (T : κ → Subalgebra ℂ B)
    (hFreeA : FreelyIndependentSubalgebras φ.toLinearMap S)
    (hFreeB : FreelyIndependentSubalgebras ψ.toLinearMap T)
    (c : κ → A) (d : κ → B)
    (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (hd : ∀ k, d k ∈ T k) (hdstar : ∀ k, star (d k) ∈ T k)
    (hMarginal : ∀ k, SameStarMoments φ ψ (c k) (d k)) : SameJointStarMoments φ ψ c d := by
  intro W
  have h := free_block_moments_unique φ.toLinearMap ψ.toLinearMap hφ hψ S T hFreeA hFreeB c d
    (blockEval_mem_subalgebra S c hc hcstar) (blockEval_mem_subalgebra T d hd hdstar)
    (fun b => wordPolynomial_expectation_eq φ.toLinearMap ψ.toLinearMap
      (starLetter (c b.1)) (starLetter (d b.1)) (hMarginal b.1) b.2)
    (W.map letterBlock)
  change φ (circularStarWord c W) = ψ (circularStarWord d W)
  simpa only [blockProduct_letterBlocks, ContinuousLinearMap.coe_coe] using h

end EllipticLaw.Abstract
