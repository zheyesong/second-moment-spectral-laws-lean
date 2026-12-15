module

public import EllipticLaw.Appendix.StarPolynomialSpace
public import EllipticLaw.Appendix.CenteredSupportFeatures
public import EllipticLaw.Appendix.DiagonalCoefficientLp
public import EllipticLaw.Appendix.BilinearCoefficientLp

/-! # Appendix A.3: independent real support coordinates for one star -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

abbrev starBlockCoordinates (P : PairLaw) (D : DiagonalLaw) {ι : Type*} : Option ι → Type
  | none => Coordinates D.dim
  | some _ => Coordinates P.dim

@[reducible] instance starBlockMeasurableSpace (P : PairLaw) (D : DiagonalLaw) {ι : Type*}
    (b : Option ι) : MeasurableSpace (starBlockCoordinates P D b) :=
  match b with
  | none => inferInstanceAs (MeasurableSpace (Coordinates D.dim))
  | some _ => inferInstanceAs (MeasurableSpace (Coordinates P.dim))

abbrev starBlockMeasure (P : PairLaw) (D : DiagonalLaw) {ι : Type*} :
    (b : Option ι) → Measure (starBlockCoordinates P D b)
  | none => D.law
  | some _ => P.law

instance starBlockProbability (P : PairLaw) (D : DiagonalLaw) {ι : Type*}
    (b : Option ι) : IsProbabilityMeasure (starBlockMeasure P D b) := by
  cases b <;> infer_instance

def starMeasure (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι] :
    Measure (StarCoordinates P D ι) := D.law.prod (Measure.pi (fun _ : ι => P.law))

instance starMeasure_probability (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (starMeasure P D ι) := by
  unfold starMeasure
  infer_instance

def starBlockSampleEquiv (P : PairLaw) (D : DiagonalLaw) (ι : Type*) :
    ((b : Option ι) → starBlockCoordinates P D b) ≃ᵐ StarCoordinates P D ι :=
  (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).trans MeasurableEquiv.prodComm

theorem starBlockSampleEquiv_measurePreserving (P : PairLaw) (D : DiagonalLaw)
    (ι : Type*) [Fintype ι] :
    MeasurePreserving (starBlockSampleEquiv P D ι)
      (Measure.pi (starBlockMeasure P D)) (starMeasure P D ι) := by
  have h : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D))
      (Measure.pi (starBlockMeasure P D))
      ((Measure.pi (fun _ : ι => P.law)).prod D.law) := by
    apply MeasurePreserving.symm (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm
    exact ⟨(MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm.measurable,
      Measure.pi_map_piOptionEquivProd (starBlockMeasure P D)⟩
  exact (measurePreserving_swap (μ := Measure.pi (fun _ : ι => P.law)) (ν := D.law)).comp h

theorem starBlockSampleEquiv_apply (P : PairLaw) (D : DiagonalLaw) {ι : Type*}
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    starBlockSampleEquiv P D ι x = (x none, fun j => x (some j)) := rfl

end EllipticLaw
