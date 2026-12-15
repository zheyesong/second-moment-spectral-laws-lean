module

public import EllipticLaw.Appendix.StarSupportFeatures

/-! # Appendix A.4: independent coupled blocks and their actual star marginals -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw}

abbrev coupledStarBlockCoordinates {ι : Type*} (b : Option ι) :=
  starBlockCoordinates P D b × starBlockCoordinates P D b

abbrev StarSupportCoupling.blockMeasure (C : StarSupportCoupling P D) {ι : Type*} :
    (b : Option ι) → Measure (coupledStarBlockCoordinates (P := P) (D := D) b)
  | none => C.diagonalCoupling
  | some _ => C.pairCoupling

instance StarSupportCoupling.block_probability (C : StarSupportCoupling P D) {ι : Type*} (b : Option ι) :
    IsProbabilityMeasure (C.blockMeasure b) := by cases b <;> infer_instance

theorem StarSupportCoupling.block_fst_preserving (C : StarSupportCoupling P D) {ι : Type*} (b : Option ι) :
    MeasurePreserving Prod.fst (C.blockMeasure b) (starBlockMeasure P D b) := by
  cases b with
  | none => exact ⟨measurable_fst, C.diagonal_fst⟩
  | some j => exact ⟨measurable_fst, C.pair_fst⟩

theorem StarSupportCoupling.block_snd_preserving (C : StarSupportCoupling P D) {ι : Type*} (b : Option ι) :
    MeasurePreserving Prod.snd (C.blockMeasure b) (C.target.blockMeasure b) := by
  cases b with
  | none => exact ⟨measurable_snd, C.diagonal_snd⟩
  | some j => exact ⟨measurable_snd, C.pair_snd⟩

def StarSupportLaw.starMeasure (L : StarSupportLaw P D) (ι : Type*) [Fintype ι] :
    Measure (StarCoordinates P D ι) := L.diagonalMeasure.prod (Measure.pi (fun _ : ι => L.pairMeasure))

theorem StarSupportLaw.blockSample_measurePreserving (L : StarSupportLaw P D) (ι : Type*) [Fintype ι] :
    MeasurePreserving (starBlockSampleEquiv P D ι) (Measure.pi L.blockMeasure) (L.starMeasure ι) := by
  have h : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D))
      (Measure.pi L.blockMeasure) ((Measure.pi (fun _ : ι => L.pairMeasure)).prod L.diagonalMeasure) := by
    apply MeasurePreserving.symm (MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm
    exact ⟨(MeasurableEquiv.piOptionEquivProd (starBlockCoordinates P D)).symm.measurable,
      Measure.pi_map_piOptionEquivProd L.blockMeasure⟩
  exact (measurePreserving_swap (μ := Measure.pi (fun _ : ι => L.pairMeasure))
    (ν := L.diagonalMeasure)).comp h

def coupledStarMeasure (C : StarSupportCoupling P D) (ι : Type*) [Fintype ι] :
    Measure ((b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) := Measure.pi C.blockMeasure

instance coupledStarMeasure_probability (C : StarSupportCoupling P D) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (coupledStarMeasure C ι) := by unfold coupledStarMeasure; infer_instance

def coupledStarLeft {ι : Type*} (x : (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) :
    StarCoordinates P D ι := starBlockSampleEquiv P D ι (fun b => (x b).1)

def coupledStarRight {ι : Type*} (x : (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) :
    StarCoordinates P D ι := starBlockSampleEquiv P D ι (fun b => (x b).2)

theorem coupledStarLeft_measurePreserving (C : StarSupportCoupling P D) (ι : Type*) [Fintype ι] :
    MeasurePreserving coupledStarLeft (coupledStarMeasure C ι) (starMeasure P D ι) :=
  (starBlockSampleEquiv_measurePreserving P D ι).comp
    (measurePreserving_pi C.blockMeasure (starBlockMeasure P D) C.block_fst_preserving)

theorem coupledStarRight_measurePreserving (C : StarSupportCoupling P D) (ι : Type*) [Fintype ι] :
    MeasurePreserving coupledStarRight (coupledStarMeasure C ι) (C.target.starMeasure ι) :=
  (C.target.blockSample_measurePreserving ι).comp
    (measurePreserving_pi C.blockMeasure C.target.blockMeasure C.block_snd_preserving)

end EllipticLaw
