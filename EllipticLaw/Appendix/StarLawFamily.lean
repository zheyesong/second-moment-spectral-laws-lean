module

public import EllipticLaw.Appendix.RealStarCoefficients
public import EllipticLaw.Appendix.CoupledStarMeasure

/-! # The original star and every bounded approximation on the same support coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def starSupportLawFamily (P : PairLaw) (D : DiagonalLaw) : Option ℕ → StarSupportLaw P D
  | none => originalStarSupportLaw P D
  | some m => boundedStarSupportLaw P D m

def starLawFamily (P : PairLaw) (D : DiagonalLaw) (m : Option ℕ) (ι : Type*) [Fintype ι] :
    Measure (StarCoordinates P D ι) :=
  (starSupportLawFamily P D m).starMeasure ι

instance starLawFamily_probability (P : PairLaw) (D : DiagonalLaw) (m : Option ℕ)
    (ι : Type*) [Fintype ι] : IsProbabilityMeasure (starLawFamily P D m ι) := by
  unfold starLawFamily StarSupportLaw.starMeasure
  infer_instance

theorem starLawFamily_none (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι] :
    starLawFamily P D none ι = starMeasure P D ι := rfl

theorem starLawFamily_some (P : PairLaw) (D : DiagonalLaw) (m : ℕ) (ι : Type*) [Fintype ι] :
    starLawFamily P D (some m) ι = (boundedStarSupportLaw P D m).starMeasure ι := rfl

theorem starSupportLawFamily_blockMeasure (P : PairLaw) (D : DiagonalLaw) (m : Option ℕ)
    {ι : Type*} : (starSupportLawFamily P D m).blockMeasure (ι := ι) = realStarBlockLawFamily P D m := by
  funext b
  cases m <;> cases b <;> rfl

theorem starLawFamily_blockSample_measurePreserving (P : PairLaw) (D : DiagonalLaw) (m : Option ℕ)
    (ι : Type*) [Fintype ι] :
    MeasurePreserving (starBlockSampleEquiv P D ι)
      (Measure.pi (realStarBlockLawFamily P D m)) (starLawFamily P D m ι) := by
  have h := (starSupportLawFamily P D m).blockSample_measurePreserving ι
  rw [starSupportLawFamily_blockMeasure] at h
  exact h

end EllipticLaw
