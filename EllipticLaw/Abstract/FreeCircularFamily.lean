module

public import EllipticLaw.Abstract.FreeCircularBrownTransfer

/-! # A free circular family with only the usual algebraic hypotheses

The structure records a normalized bounded functional, free unital containing
algebras, membership of the generators and their adjoints, and circular marginal
star laws. Its Brown law is selected from the proved existence and uniqueness
theorem and is then proved equal to the concrete comparison measure.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

structure FreeCircularFamily (κ A : Type*) [DecidableEq κ] [CStarAlgebra A] where
  state : A →L[ℂ] ℂ
  normalized : state 1 = 1
  algebras : κ → Subalgebra ℂ A
  free : FreelyIndependentSubalgebras state.toLinearMap algebras
  generator : κ → A
  mem : ∀ k, generator k ∈ algebras k
  star_mem : ∀ k, star (generator k) ∈ algebras k
  circular_marginals : HasCircularMarginals state generator

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem freeFamily_jointLaw (R : FreeCircularFamily (ι × ι) A) :
    HasStandardCircularJointLaw R.state R.generator :=
  freelyIndependent_circularMarginals_jointLaw R.state R.normalized R.algebras R.free
    R.generator R.mem R.star_mem R.circular_marginals

theorem freeFamily_existsUnique_brownLaw (R : FreeCircularFamily (ι × ι) A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∃! ν : MeasureTheory.ProbabilityMeasure ℂ,
      IsBrownLaw (matrixTraceState R.state) (deformedProfileMatrix S a R.generator) ν :=
  circularProfile_existsUnique_brownLaw R.state R.generator (freeFamily_jointLaw R) S hS a

def freeFamilyBrownMeasure (R : FreeCircularFamily (ι × ι) A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) : MeasureTheory.ProbabilityMeasure ℂ :=
  Classical.choose (freeFamily_existsUnique_brownLaw R S hS a)

theorem freeFamilyBrownMeasure_isBrownLaw (R : FreeCircularFamily (ι × ι) A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsBrownLaw (matrixTraceState R.state) (deformedProfileMatrix S a R.generator)
      (freeFamilyBrownMeasure R S hS a) :=
  (Classical.choose_spec (freeFamily_existsUnique_brownLaw R S hS a)).1

theorem freeFamilyBrownMeasure_eq_fock (R : FreeCircularFamily (ι × ι) A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    freeFamilyBrownMeasure R S hS a = fockBrownMeasure S hS a :=
  circularProfile_brownLaw_unique R.state R.generator (freeFamily_jointLaw R) S hS a _
    (freeFamilyBrownMeasure_isBrownLaw R S hS a)

theorem freeFamilyBrownMeasure_independent_of_realization
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (R : FreeCircularFamily (ι × ι) A) (Q : FreeCircularFamily (ι × ι) B)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    freeFamilyBrownMeasure R S hS a = freeFamilyBrownMeasure Q S hS a := by
  rw [freeFamilyBrownMeasure_eq_fock, freeFamilyBrownMeasure_eq_fock]

end EllipticLaw.Abstract
