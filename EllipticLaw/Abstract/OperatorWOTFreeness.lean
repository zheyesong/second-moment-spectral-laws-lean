module

public import EllipticLaw.Abstract.CircularFreenessEquivalence
public import EllipticLaw.Abstract.FreenessSeparateClosure
public import EllipticLaw.Section4.FockVonNeumannTrace

/-! # Ordinary freeness of weak-operator closed generator algebras

Only weak-operator continuity of the state is needed for this closure step.
The state on weak-topology operators is the same algebraic linear functional.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq κ]

def operatorWOTState (φ : (H →L[ℂ] H) →L[ℂ] ℂ) : (H →WOT[ℂ] H) →ₗ[ℂ] ℂ :=
  φ.toLinearMap.comp (ContinuousLinearMapWOT.algEquiv ℂ).toLinearMap

def generatorWOTAlgebra (X : H →L[ℂ] H) : Subalgebra ℂ (H →WOT[ℂ] H) :=
  ((generatorPolynomialAlgebra X).map (ContinuousLinearMapWOT.algEquiv ℂ).symm.toAlgHom).topologicalClosure

theorem circularJointLaw_wot_freeness
    (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (hCont : Continuous (operatorWOTState φ))
    (c : κ → (H →L[ℂ] H)) (h : HasStandardCircularJointLaw φ c) :
    FreelyIndependentSubalgebras (operatorWOTState φ) (fun i => generatorWOTAlgebra (c i)) := by
  apply freelyIndependentSubalgebras_separateClosure (operatorWOTState φ) hCont
    (show operatorWOTState φ 1 = 1 from standardCircularJointLaw_one φ c h)
  exact freelyIndependentSubalgebras_map φ.toLinearMap (operatorWOTState φ)
    (fun i => generatorPolynomialAlgebra (c i)) (ContinuousLinearMapWOT.algEquiv ℂ).symm.toAlgHom
    (fun _ => rfl) (circularJointLaw_polynomial_freeness φ c h)

theorem generator_mem_wotAlgebra (X : H →L[ℂ] H) :
    (ContinuousLinearMapWOT.algEquiv ℂ).symm X ∈ generatorWOTAlgebra X :=
  Subalgebra.le_topologicalClosure _ ⟨X, generator_mem_polynomialAlgebra X, rfl⟩

theorem generator_star_mem_wotAlgebra (X : H →L[ℂ] H) :
    (ContinuousLinearMapWOT.algEquiv ℂ).symm (star X) ∈ generatorWOTAlgebra X :=
  Subalgebra.le_topologicalClosure _ ⟨star X, generator_star_mem_polynomialAlgebra X, rfl⟩

theorem circularJointLaw_iff_wot_free_circularMarginals
    (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (hφ : φ 1 = 1)
    (hCont : Continuous (operatorWOTState φ)) (c : κ → (H →L[ℂ] H)) :
    HasStandardCircularJointLaw φ c ↔ HasCircularMarginals φ c ∧
      FreelyIndependentSubalgebras (operatorWOTState φ) (fun i => generatorWOTAlgebra (c i)) := by
  constructor
  · intro h
    exact ⟨circularJointLaw_marginals φ c h, circularJointLaw_wot_freeness φ hCont c h⟩
  · rintro ⟨hm, hf⟩
    have hFree := freelyIndependentSubalgebras_comap φ.toLinearMap (operatorWOTState φ)
      (fun i => generatorWOTAlgebra (c i)) (ContinuousLinearMapWOT.algEquiv ℂ).symm.toAlgHom
      (fun _ => rfl) hf
    exact freelyIndependent_circularMarginals_jointLaw φ hφ _ hFree c
      (fun i => generator_mem_wotAlgebra (c i)) (fun i => generator_star_mem_wotAlgebra (c i)) hm

theorem fockCircular_wot_generatorAlgebras_free :
    FreelyIndependentSubalgebras (operatorWOTState (fockVacuumState (α := κ × Bool)))
      (fun i : κ => generatorWOTAlgebra (fockCircular i)) := by
  apply circularJointLaw_wot_freeness fockVacuumState fockVacuumState_wot_continuous
  intro W
  change fockVacuumState (circularStarWord (fockCircular (κ := κ)) W) = _
  have hWord : circularStarWord (fockCircular (κ := κ)) W = fockWordOperator W := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      change (if a.2 then star (fockCircular a.1) else fockCircular a.1) *
        circularStarWord (fockCircular (κ := κ)) W = fockWordOperator (a :: W)
      rw [ih, fockWordOperator_cons]
      rcases a with ⟨i, b⟩
      cases b <;> rfl
  rw [hWord]
  exact fockCircular_joint_wick_moments W

end EllipticLaw.Abstract
