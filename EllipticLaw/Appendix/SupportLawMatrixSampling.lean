module

public import EllipticLaw.Appendix.DeterminantTransport

/-! # The actual original and target matrix marginals of the star coupling -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def StarSupportLaw.sampleMeasure {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (n : ℕ) : Measure (SampleSpace P D n) :=
  (Measure.pi (fun _ : Fin n => L.diagonalMeasure)).prod
    (Measure.pi (fun _ : UpperEdge n => L.pairMeasure))

instance StarSupportLaw.sampleMeasure_probability {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (n : ℕ) : IsProbabilityMeasure (L.sampleMeasure n) := by
  unfold StarSupportLaw.sampleMeasure
  infer_instance

theorem StarSupportLaw.pairGrid_restriction_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Fin n → Coordinates P.dim =>
      fun e : UpperEdge n => x e.1.1 e.1.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => L.pairMeasure)))
      (Measure.pi (fun _ : UpperEdge n => L.pairMeasure)) := by
  have hflat : MeasurePreserving
      (fun x : Fin n → Fin n → Coordinates P.dim => fun p : Fin n × Fin n => x p.1 p.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => L.pairMeasure)))
      (Measure.pi (fun _ : Fin n × Fin n => L.pairMeasure)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [infinitePi_eq_pi] using!
      infinitePi_map_curry_symm (fun _ : Fin n => fun _ : Fin n => L.pairMeasure)
  have hrestrict : MeasurePreserving
      (fun x : Fin n × Fin n → Coordinates P.dim => fun e : UpperEdge n => x e.1)
      (Measure.pi (fun _ : Fin n × Fin n => L.pairMeasure))
      (Measure.pi (fun _ : UpperEdge n => L.pairMeasure)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin n × Fin n => L.pairMeasure)
        (f := fun e : UpperEdge n => e.1) Subtype.val_injective)
  exact hrestrict.comp hflat

theorem StarSupportLaw.assembleOwnedStars_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (n : ℕ) :
    MeasurePreserving (assembleOwnedStars P D (n := n))
      (Measure.pi (fun _ : Fin n => L.starMeasure (Fin n))) (L.sampleMeasure n) := by
  have hs := measurePreserving_arrowProdEquivProdArrow (Coordinates D.dim)
    (Fin n → Coordinates P.dim) (Fin n) (fun _ => L.diagonalMeasure)
    (fun _ => Measure.pi (fun _ : Fin n => L.pairMeasure))
  have hp := (MeasurePreserving.id (Measure.pi (fun _ : Fin n => L.diagonalMeasure))).prod
    (L.pairGrid_restriction_measurePreserving n)
  exact hp.comp hs

theorem coupledOwnedStarsLeft_sample_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving (fun x => assembleOwnedStars P D (coupledOwnedStarsLeft x))
      (coupledOwnedStarMeasure C n) (sampleMeasure P D n) :=
  (assembleOwnedStars_measurePreserving P D n).comp (coupledOwnedStarsLeft_measurePreserving C n)

theorem coupledOwnedStarsRight_sample_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving (fun x => assembleOwnedStars P D (coupledOwnedStarsRight x))
      (coupledOwnedStarMeasure C n) (C.target.sampleMeasure n) :=
  (C.target.assembleOwnedStars_measurePreserving n).comp (coupledOwnedStarsRight_measurePreserving C n)

end EllipticLaw
