module

public import EllipticLaw.Appendix.CoupledMatrixSampling

/-! # The exact joint coupling law after discarding unused star coordinates

This identifies the owned-star construction with independent copies of the
given pair and diagonal couplings at the actual matrix sites, jointly in both
matrix samples.
-/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem grid_upper_measurePreserving {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Fin n → E => fun e : UpperEdge n => x e.1.1 e.1.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : UpperEdge n => μ)) := by
  have hflat : MeasurePreserving
      (fun x : Fin n → Fin n → E => fun p : Fin n × Fin n => x p.1 p.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin n × Fin n => μ)) := by
    refine ⟨by fun_prop,?_⟩
    simpa only [infinitePi_eq_pi] using!
      infinitePi_map_curry_symm (fun _ : Fin n => fun _ : Fin n => μ)
  have hrestrict : MeasurePreserving
      (fun x : Fin n × Fin n → E => fun e : UpperEdge n => x e.1)
      (Measure.pi (fun _ : Fin n × Fin n => μ)) (Measure.pi (fun _ : UpperEdge n => μ)) := by
    refine ⟨by fun_prop,?_⟩
    simpa only [infinitePi_eq_pi] using!
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin n × Fin n => μ)
        (f := fun e : UpperEdge n => e.1) Subtype.val_injective)
  exact hrestrict.comp hflat

def coupledStarSplitEquiv (P : PairLaw) (D : DiagonalLaw) (ι : Type*) :
    ((b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) ≃ᵐ
      ((Coordinates D.dim × Coordinates D.dim) × (ι → Coordinates P.dim × Coordinates P.dim)) :=
  (MeasurableEquiv.piOptionEquivProd
    (fun b : Option ι => coupledStarBlockCoordinates (P := P) (D := D) b)).trans MeasurableEquiv.prodComm

theorem coupledStarSplit_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (ι : Type*) [Fintype ι] :
    MeasurePreserving (coupledStarSplitEquiv P D ι) (coupledStarMeasure C ι)
      (C.diagonalCoupling.prod (Measure.pi (fun _ : ι => C.pairCoupling))) := by
  let e := MeasurableEquiv.piOptionEquivProd
    (fun b : Option ι => coupledStarBlockCoordinates (P := P) (D := D) b)
  have h : MeasurePreserving e (coupledStarMeasure C ι)
      ((Measure.pi (fun _ : ι => C.pairCoupling)).prod C.diagonalCoupling) := by
    apply MeasurePreserving.symm e.symm
    exact ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd C.blockMeasure⟩
  exact (measurePreserving_swap (μ := Measure.pi (fun _ : ι => C.pairCoupling))
    (ν := C.diagonalCoupling)).comp h

def coupledOwnedStarsToSamples {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledOwnedStars P D n) : CoupledMatrixSamples P D n :=
  (fun i => x i none,fun e => x e.1.1 (some e.1.2))

theorem coupledOwnedStarsToSamples_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving coupledOwnedStarsToSamples (coupledOwnedStarMeasure C n)
      (coupledMatrixSampleMeasure C n) := by
  have h0 := measurePreserving_pi (fun _ : Fin n => coupledStarMeasure C (Fin n))
    (fun _ : Fin n => C.diagonalCoupling.prod (Measure.pi (fun _ : Fin n => C.pairCoupling)))
    (fun _ => coupledStarSplit_measurePreserving C (Fin n))
  have h1 := measurePreserving_arrowProdEquivProdArrow
    (Coordinates D.dim × Coordinates D.dim) (Fin n → Coordinates P.dim × Coordinates P.dim)
    (Fin n) (fun _ => C.diagonalCoupling) (fun _ => Measure.pi (fun _ : Fin n => C.pairCoupling))
  have h2 := (MeasurePreserving.id (Measure.pi (fun _ : Fin n => C.diagonalCoupling))).prod
    (grid_upper_measurePreserving C.pairCoupling n)
  exact h2.comp (h1.comp h0)

theorem coupledOwnedStarsToSamples_left {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledOwnedStars P D n) :
    coupledMatrixSampleLeft (coupledOwnedStarsToSamples x)=
      assembleOwnedStars P D (coupledOwnedStarsLeft x) := rfl

theorem coupledOwnedStarsToSamples_right {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledOwnedStars P D n) :
    coupledMatrixSampleRight (coupledOwnedStarsToSamples x)=
      assembleOwnedStars P D (coupledOwnedStarsRight x) := rfl

end EllipticLaw
