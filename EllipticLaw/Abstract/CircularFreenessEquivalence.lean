module

public import EllipticLaw.Abstract.FreeCircularJointLaw
public import EllipticLaw.Abstract.JointPolynomialFreeness
public import EllipticLaw.Abstract.FreenessNormClosure

/-! # Equivalence of the circular Wick law and centered-subalgebra freeness -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {κ A : Type*} [DecidableEq κ] [CStarAlgebra A]

theorem circularJointLaw_polynomial_freeness (φ : A →L[ℂ] ℂ) (c : κ → A)
    (h : HasStandardCircularJointLaw φ c) :
    FreelyIndependentSubalgebras φ.toLinearMap (fun i => generatorPolynomialAlgebra (c i)) := by
  apply sameJointStarMoments_polynomial_freeness (A := A) (B := fockCircularCStarAlgebra κ)
    φ (fockCircularCStarState κ) c fockCircularGenerator
    (sameJointStarMoments_of_standard φ (fockCircularCStarState κ) c fockCircularGenerator
      h fockCStar_standard_joint_law)
    fockGeneratorLocalAlgebra fockGeneratorLocalAlgebras_free
    fockCircularGenerator_mem_local fockCircularGenerator_star_mem_local

theorem circularJointLaw_closed_freeness (φ : A →L[ℂ] ℂ) (c : κ → A)
    (h : HasStandardCircularJointLaw φ c) :
    FreelyIndependentSubalgebras φ.toLinearMap
      (fun i => (generatorPolynomialAlgebra (c i)).topologicalClosure) :=
  freelyIndependentSubalgebras_topologicalClosure φ (standardCircularJointLaw_one φ c h)
    _ (circularJointLaw_polynomial_freeness φ c h)

theorem circularJointLaw_iff_free_circularMarginals
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (c : κ → A) :
    HasStandardCircularJointLaw φ c ↔ HasCircularMarginals φ c ∧
      FreelyIndependentSubalgebras φ.toLinearMap
        (fun i => (generatorPolynomialAlgebra (c i)).topologicalClosure) := by
  constructor
  · intro h
    exact ⟨circularJointLaw_marginals φ c h, circularJointLaw_closed_freeness φ c h⟩
  · rintro ⟨hm, hf⟩
    exact freelyIndependent_circularMarginals_jointLaw φ hφ _ hf c
      (fun i => (generatorPolynomialAlgebra (c i)).le_topologicalClosure
        (generator_mem_polynomialAlgebra (c i)))
      (fun i => (generatorPolynomialAlgebra (c i)).le_topologicalClosure
        (generator_star_mem_polynomialAlgebra (c i))) hm

end EllipticLaw.Abstract
