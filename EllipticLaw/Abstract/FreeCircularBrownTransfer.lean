module

public import EllipticLaw.Abstract.CircularFreenessEquivalence

/-! # Brown-law existence, uniqueness and full positive-height transfer for free circular profiles -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem circularProfile_zeroHeight_limit (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => regularizedLogPotential (matrixTraceState φ)
      (deformedProfileMatrix S a c) (η n) z) atTop
      (nhds (measureLogPotential (fockBrownMeasure S hS a) z)) := by
  simp_rw [circularProfile_regularizedLogPotential_eq φ c hCircular S a (hη _) z]
  exact fockBrownMeasure_cfc_limit_off_centers S hS a z hz η hη hlim

theorem circularProfile_existsUnique_brownLaw (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) :
    ∃! ν : ProbabilityMeasure ℂ, IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) ν := by
  refine ⟨fockBrownMeasure S hS a, circularProfile_isBrownLaw φ c hCircular S hS a, ?_⟩
  intro ν hν
  exact circularProfile_brownLaw_unique φ c hCircular S hS a ν hν

theorem freeCircularProfile_existsUnique_brownLaw
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (T : ι × ι → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap T)
    (c : ι × ι → A) (hc : ∀ k, c k ∈ T k) (hcstar : ∀ k, star (c k) ∈ T k)
    (hMarginal : HasCircularMarginals φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∃! ν : ProbabilityMeasure ℂ, IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) ν :=
  circularProfile_existsUnique_brownLaw φ c
    (freelyIndependent_circularMarginals_jointLaw φ hφ T hFree c hc hcstar hMarginal) S hS a

theorem freeCircularProfile_brownLaw_eq_fock
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (T : ι × ι → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap T)
    (c : ι × ι → A) (hc : ∀ k, c k ∈ T k) (hcstar : ∀ k, star (c k) ∈ T k)
    (hMarginal : HasCircularMarginals φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (ν : ProbabilityMeasure ℂ)
    (hν : IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) ν) :
    ν = fockBrownMeasure S hS a :=
  circularProfile_brownLaw_unique φ c
    (freelyIndependent_circularMarginals_jointLaw φ hφ T hFree c hc hcstar hMarginal) S hS a ν hν

theorem freeCircularProfile_zeroHeight_limit
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (T : ι × ι → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap T)
    (c : ι × ι → A) (hc : ∀ k, c k ∈ T k) (hcstar : ∀ k, star (c k) ∈ T k)
    (hMarginal : HasCircularMarginals φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (z : ℂ) (hz : ∀ i, a i ≠ z)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => regularizedLogPotential (matrixTraceState φ)
      (deformedProfileMatrix S a c) (η n) z) atTop
      (nhds (measureLogPotential (fockBrownMeasure S hS a) z)) :=
  circularProfile_zeroHeight_limit φ c
    (freelyIndependent_circularMarginals_jointLaw φ hφ T hFree c hc hcstar hMarginal)
    S hS a z hz η hη hlim

end EllipticLaw.Abstract
