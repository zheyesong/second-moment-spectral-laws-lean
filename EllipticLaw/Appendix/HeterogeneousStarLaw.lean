module

public import EllipticLaw.Appendix.SupportLawEnvelope
public import EllipticLaw.Appendix.CoupledStarMeasure

/-! # Different centered pair laws in a single star

Only the active pair or diagonal part of each support law is used. Unused parts
carry no extra density or moment assumptions.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def StarSupportLaw.withDiagonal {P : PairLaw} {D : DiagonalLaw}
    (A B : StarSupportLaw P D) : StarSupportLaw P D :=
  { A with
    diagonalMeasure := B.diagonalMeasure
    diagonalProbability := B.diagonalProbability
    diagonalCoordinates_memLp := B.diagonalCoordinates_memLp
    diagonalCoordinates_centered := B.diagonalCoordinates_centered
    diagonal_variance := B.diagonal_variance }

abbrev HeterogeneousStarLaw (P : PairLaw) (D : DiagonalLaw) (ι : Type*) :=
  Option ι → StarSupportLaw P D

def heterogeneousBlockMeasure {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (b : Option ι) : Measure (starBlockCoordinates P D b) :=
  (F b).blockMeasure b

instance heterogeneousBlockMeasure_probability {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (b : Option ι) : IsProbabilityMeasure (heterogeneousBlockMeasure F b) := by
  unfold heterogeneousBlockMeasure
  infer_instance

def heterogeneousStarMeasure {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι]
    (F : HeterogeneousStarLaw P D ι) : Measure (StarCoordinates P D ι) :=
  (F none).diagonalMeasure.prod (Measure.pi (fun j : ι => (F (some j)).pairMeasure))

instance heterogeneousStarMeasure_probability {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι]
    (F : HeterogeneousStarLaw P D ι) : IsProbabilityMeasure (heterogeneousStarMeasure F) := by
  unfold heterogeneousStarMeasure
  infer_instance

theorem heterogeneousBlockSample_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    {ι : Type*} [Fintype ι] (F : HeterogeneousStarLaw P D ι) :
    MeasurePreserving (starBlockSampleEquiv P D ι)
      (Measure.pi (heterogeneousBlockMeasure F)) (heterogeneousStarMeasure F) := by
  have h : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D))
      (Measure.pi (heterogeneousBlockMeasure F))
      ((Measure.pi (fun j : ι => (F (some j)).pairMeasure)).prod (F none).diagonalMeasure) := by
    apply MeasurePreserving.symm (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm
    exact ⟨(MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm.measurable,
      Measure.pi_map_piOptionEquivProd (heterogeneousBlockMeasure F)⟩
  exact (MeasureTheory.Measure.measurePreserving_swap
    (μ := Measure.pi (fun j : ι => (F (some j)).pairMeasure)) (ν := (F none).diagonalMeasure)).comp h

def HasHeterogeneousStarEnvelope {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) (B : ℝ≥0) (M : ℝ) : Prop :=
  (F none).diagonalMeasure ≤ (B:ℝ≥0∞) • volume ∧
    ∀ j : ι, (F (some j)).pairMeasure ≤ (B:ℝ≥0∞) • volume ∧
      (∫ x, ‖P.U x*P.V x‖^2 ∂(F (some j)).pairMeasure) ≤ M

theorem heterogeneous_pair_diagonal_envelope {P : PairLaw} {D : DiagonalLaw} {ι : Type*}
    (F : HeterogeneousStarLaw P D ι) {B : ℝ≥0} {M : ℝ}
    (hF : HasHeterogeneousStarEnvelope F B M) (j : ι) :
    HasStarLawEnvelope ((F (some j)).withDiagonal (F none)) B M :=
  ⟨(hF.2 j).1,hF.1,(hF.2 j).2⟩

end EllipticLaw
