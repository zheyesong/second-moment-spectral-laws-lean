module

public import EllipticLaw.Appendix.ActualStarRepresentation
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # Sampling the actual matrix from independent owned stars

Each star includes unused coordinates, which are simply discarded. The map to
the original sample space preserves its probability law exactly.
-/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev IndependentStars (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :=
  Fin n → StarCoordinates P D (Fin n)

def independentStarMeasure (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Measure (IndependentStars P D n) := Measure.pi (fun _ => starMeasure P D (Fin n))

instance independentStarMeasure_probability (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    IsProbabilityMeasure (independentStarMeasure P D n) := by
  unfold independentStarMeasure
  infer_instance

def assembleOwnedStars (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (x : IndependentStars P D n) : SampleSpace P D n :=
  (fun i => (x i).1, fun e => (x e.1.1).2 e.1.2)

theorem assembleOwnedStars_measurable (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Measurable (assembleOwnedStars P D (n := n)) := by
  unfold assembleOwnedStars
  fun_prop

theorem pairGrid_restriction_measurePreserving (P : PairLaw) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Fin n → Coordinates P.dim =>
      fun e : UpperEdge n => x e.1.1 e.1.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => P.law)))
      (Measure.pi (fun _ : UpperEdge n => P.law)) := by
  have hflat : MeasurePreserving
      (fun x : Fin n → Fin n → Coordinates P.dim => fun p : Fin n × Fin n => x p.1 p.2)
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => P.law)))
      (Measure.pi (fun _ : Fin n × Fin n => P.law)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [infinitePi_eq_pi] using!
      infinitePi_map_curry_symm (fun _ : Fin n => fun _ : Fin n => P.law)
  have hrestrict : MeasurePreserving
      (fun x : Fin n × Fin n → Coordinates P.dim => fun e : UpperEdge n => x e.1)
      (Measure.pi (fun _ : Fin n × Fin n => P.law))
      (Measure.pi (fun _ : UpperEdge n => P.law)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin n × Fin n => P.law)
        (f := fun e : UpperEdge n => e.1) Subtype.val_injective)
  exact hrestrict.comp hflat

theorem assembleOwnedStars_measurePreserving (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    MeasurePreserving (assembleOwnedStars P D (n := n))
      (independentStarMeasure P D n) (sampleMeasure P D n) := by
  have hs := measurePreserving_arrowProdEquivProdArrow (Coordinates D.dim)
    (Fin n → Coordinates P.dim) (Fin n) (fun _ => D.law)
    (fun _ => Measure.pi (fun _ : Fin n => P.law))
  have hp := (MeasurePreserving.id (Measure.pi (fun _ : Fin n => D.law))).prod
    (pairGrid_restriction_measurePreserving P n)
  exact hp.comp hs

theorem assembleOwnedStars_update (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (x : IndependentStars P D n) (i : Fin n) (y : StarCoordinates P D (Fin n)) :
    assembleOwnedStars P D (Function.update x i y) =
      replaceOwnedStarSample P D i (assembleOwnedStars P D x) y := by
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j; simp [assembleOwnedStars, replaceOwnedStarSample]
    · simp [assembleOwnedStars, replaceOwnedStarSample, Function.update_of_ne hj]
  · funext e
    by_cases he : e.1.1 = i
    · simp [assembleOwnedStars, replaceOwnedStarSample, he]
    · simp [assembleOwnedStars, replaceOwnedStarSample, he]

end EllipticLaw
