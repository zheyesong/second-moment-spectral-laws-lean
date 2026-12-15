module

public import EllipticLaw.Abstract.RegularizedLogTransfer
public import EllipticLaw.Section4.FockSpatialBrownMeasure

/-! # The Brown logarithmic-potential characterization is representation independent

The predicate contains no existence assertion. Star-moment agreement transfers
it in both directions, and the existing concrete existence theorem supplies a
unique actual probability law for every operator with the concrete star-law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]

def IsBrownLaw (φ : A →L[ℂ] ℂ) (X : A) (ν : ProbabilityMeasure ℂ) : Prop :=
  (∃ R : ℝ, ∀ᵐ w ∂(ν : Measure ℂ), ‖w‖ ≤ R) ∧
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto
      (fun n : ℕ => regularizedLogPotential φ X (Real.exp (-(n : ℝ))) z) atTop
      (nhds (measureLogPotential ν z))

theorem IsBrownLaw.unique {φ : A →L[ℂ] ℂ} {X : A} {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsBrownLaw φ X μ) (hν : IsBrownLaw φ X ν) : μ = ν := by
  obtain ⟨⟨R, hR⟩, hμ⟩ := hμ
  obtain ⟨⟨T, hT⟩, hν⟩ := hν
  apply ProbabilityMeasure.toMeasure_injective
  apply logmoment_measure_eq_of_ae_potential_eq (μ : Measure ℂ) (ν : Measure ℂ)
    (compact_log_norm_square_integrable _ hR) (compact_log_norm_square_integrable _ hT)
  filter_upwards [hμ, hν] with z hμz hνz
  exact tendsto_nhds_unique hμz hνz

theorem isBrownLaw_iff_of_sameStarMoments (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (X : A) (Y : B) (hLaw : SameStarMoments φ ψ X Y) (ν : ProbabilityMeasure ℂ) :
    IsBrownLaw φ X ν ↔ IsBrownLaw ψ Y ν := by
  unfold IsBrownLaw
  simp_rw [regularizedLogPotential_eq φ ψ X Y hLaw (Real.exp_pos _) _]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrownMeasure_isBrownLaw (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsBrownLaw fockNormalizedMatrixTrace (fockDeformedMatrix S a) (fockBrownMeasure S hS a) := by
  have h := fockBrownMeasure_isSpatialBrownMeasure S hS a
  unfold IsSpatialBrownMeasure at h
  simp_rw [fockSpatialRegularizedLogPotential_eq S a (Real.exp_pos _) _] at h
  exact h

theorem existsUnique_brownLaw_of_fock_starMoments (φ : A →L[ℂ] ℂ) (X : A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (hLaw : SameStarMoments φ fockNormalizedMatrixTrace X (fockDeformedMatrix S a)) :
    ∃! ν : ProbabilityMeasure ℂ, IsBrownLaw φ X ν := by
  have hBrown : IsBrownLaw φ X (fockBrownMeasure S hS a) :=
    (isBrownLaw_iff_of_sameStarMoments (A := A) (B := FockProfileMatrixAlgebra ι)
      φ fockNormalizedMatrixTrace X (fockDeformedMatrix S a) hLaw (fockBrownMeasure S hS a)).mpr
      (fockBrownMeasure_isBrownLaw S hS a)
  exact ⟨fockBrownMeasure S hS a, hBrown, fun ν hν => hν.unique hBrown⟩

theorem brownLaw_eq_fock_of_sameStarMoments (φ : A →L[ℂ] ℂ) (X : A)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (hLaw : SameStarMoments φ fockNormalizedMatrixTrace X (fockDeformedMatrix S a))
    (ν : ProbabilityMeasure ℂ) (hν : IsBrownLaw φ X ν) : ν = fockBrownMeasure S hS a := by
  exact hν.unique ((isBrownLaw_iff_of_sameStarMoments (A := A) (B := FockProfileMatrixAlgebra ι)
    φ fockNormalizedMatrixTrace X (fockDeformedMatrix S a) hLaw (fockBrownMeasure S hS a)).mpr
    (fockBrownMeasure_isBrownLaw S hS a))

end EllipticLaw.Abstract
