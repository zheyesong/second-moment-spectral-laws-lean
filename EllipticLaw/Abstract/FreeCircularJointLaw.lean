module

public import EllipticLaw.Abstract.FreeJointStarUniqueness
public import EllipticLaw.Abstract.FockPolynomialFreeness
public import EllipticLaw.Abstract.StandardCircularRepresentation

/-! # Ordinary freeness and circular marginals imply the circular Wick joint law

The marginal hypothesis involves only words in a single generator and its
adjoint. No mixed moments or joint-law hypothesis occurs in the conclusion's
inputs.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {κ A : Type*} [DecidableEq κ] [CStarAlgebra A]

def HasCircularMarginals (φ : A →L[ℂ] ℂ) (c : κ → A) : Prop :=
  ∀ k (W : List Bool), φ (wordEval (starLetter (c k)) W) =
    (circularWickCount (W.map (fun b => (k, b))) : ℂ)

theorem circularStarWord_singleColor (c : κ → A) (k : κ) (W : List Bool) :
    circularStarWord c (W.map (fun b => (k, b))) = wordEval (starLetter (c k)) W := by
  simp only [circularStarWord, wordEval, List.map_map, Function.comp_def, starLetter]
  rfl

theorem circularJointLaw_marginals (φ : A →L[ℂ] ℂ) (c : κ → A)
    (h : HasStandardCircularJointLaw φ c) : HasCircularMarginals φ c := by
  intro k W
  rw [← circularStarWord_singleColor]
  exact h _

theorem freelyIndependent_circularMarginals_jointLaw
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (S : κ → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap S)
    (c : κ → A) (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (hMarginal : HasCircularMarginals φ c) : HasStandardCircularJointLaw φ c := by
  have hFock := circularJointLaw_marginals (fockCircularCStarState κ)
    (fockCircularGenerator (κ := κ)) fockCStar_standard_joint_law
  have hSame : ∀ k, SameStarMoments φ (fockCircularCStarState κ) (c k) (fockCircularGenerator k) := by
    intro k W
    exact (hMarginal k W).trans (hFock k W).symm
  have hJoint := free_sameMarginalStarMoments_sameJointStarMoments
    (A := A) (B := fockCircularCStarAlgebra κ) φ (fockCircularCStarState κ) hφ fockCircularCStarState_one
    S fockGeneratorLocalAlgebra hFree fockGeneratorLocalAlgebras_free c fockCircularGenerator
    hc hcstar fockCircularGenerator_mem_local fockCircularGenerator_star_mem_local hSame
  intro W
  exact (hJoint W).trans (fockCStar_standard_joint_law W)

variable [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem freeCircularProfile_regularizedLogPotential_eq
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (T : ι × ι → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap T)
    (c : ι × ι → A) (hc : ∀ k, c k ∈ T k) (hcstar : ∀ k, star (c k) ∈ T k)
    (hMarginal : HasCircularMarginals φ c) (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    regularizedLogPotential (matrixTraceState φ) (deformedProfileMatrix S a c) η z =
      fockRegularizedLogPotential S a η z :=
  circularProfile_regularizedLogPotential_eq φ c
    (freelyIndependent_circularMarginals_jointLaw φ hφ T hFree c hc hcstar hMarginal) S a hη z

theorem freeCircularProfile_isBrownLaw
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (T : ι × ι → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap T)
    (c : ι × ι → A) (hc : ∀ k, c k ∈ T k) (hcstar : ∀ k, star (c k) ∈ T k)
    (hMarginal : HasCircularMarginals φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) (fockBrownMeasure S hS a) :=
  circularProfile_isBrownLaw φ c
    (freelyIndependent_circularMarginals_jointLaw φ hφ T hFree c hc hcstar hMarginal) S hS a

end EllipticLaw.Abstract
