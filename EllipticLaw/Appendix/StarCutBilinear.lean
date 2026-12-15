module

public import EllipticLaw.Appendix.StarCutMatrix
public import EllipticLaw.Appendix.NumericStarPolynomial
public import EllipticLaw.Appendix.BilinearPairFunctions

/-! # Exact bilinear representation of the crossing part of a star polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem RealStarCoefficients.cutCoordinate_term (c : RealStarCoefficients P D ι)
    (J : Finset ι) (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J)
    (t : {e : OrderedEdge ι // edgeCrosses J e} × (Fin P.dim × Fin P.dim)) :
    c.cutCoefficient J ((cutCoordinateEquiv J P.dim) t).1 ((cutCoordinateEquiv J P.dim) t).2 *
      y (starCutLeftFinEquiv P D J (.inr ((cutCoordinateEquiv J P.dim) t).1)) *
      z (starCutRightFinEquiv P D J ((cutCoordinateEquiv J P.dim) t).2) =
    c.cross t.1.1 t.2.1 t.2.2 *
      (starCutNumericEquiv P D J).symm (y,z) (some t.1.1.1.1) t.2.1 *
      (starCutNumericEquiv P D J).symm (y,z) (some t.1.1.1.2) t.2.2 := by
  rw [c.cutCoefficient_reindex]
  rcases t with ⟨e,i,j⟩
  by_cases hi : e.1.1.1 ∈ J
  · rw [cutCoordinateEquiv_of_left e i j hi]
    rw [starCutNumeric_decode_left P D J y z ⟨e.1.1.1,hi⟩ i,
      starCutNumeric_decode_right P D J y z ⟨e.1.1.2,edgeCrosses_not_right_of_left e.2 hi⟩ j]
  · rw [cutCoordinateEquiv_of_right e i j hi]
    rw [starCutNumeric_decode_right P D J y z ⟨e.1.1.1,hi⟩ i,
      starCutNumeric_decode_left P D J y z ⟨e.1.1.2,edgeCrosses_right_of_not_left e.2 hi⟩ j]
    ring

theorem RealStarCoefficients.numericCutEval_bilinear (c : RealStarCoefficients P D ι)
    (J : Finset ι) (y : StarCutLeftVector P D J) (z : StarCutRightVector P D J) :
    coordinateBilinearForm (c.cutMatrix J) y z =
      (c.numericCutEval J ((starCutNumericEquiv P D J).symm (y,z)):ℂ) := by
  classical
  let eL := starCutLeftFinEquiv P D J
  let eR := starCutRightFinEquiv P D J
  let eC := cutCoordinateEquiv J P.dim
  let x := (starCutNumericEquiv P D J).symm (y,z)
  change (∑ i, ∑ j, c.cutMatrix J i j*(y i:ℂ)*(z j:ℂ)) = _
  calc
    _ = ∑ a : StarCutLeftIndex P D J, ∑ b : StarCutRightIndex P J,
        c.cutMatrix J (eL a) (eR b)*(y (eL a):ℂ)*(z (eR b):ℂ) := by
      rw [← eL.sum_comp (fun i => ∑ j, c.cutMatrix J i j*(y i:ℂ)*(z j:ℂ))]
      apply Finset.sum_congr rfl
      intro a _
      exact (eR.sum_comp (fun j => c.cutMatrix J (eL a) j*(y (eL a):ℂ)*(z j:ℂ))).symm
    _ = ∑ a : StarCutLeftIndex P D J, ∑ b : StarCutRightIndex P J,
        (c.extendedCutCoefficient J a b*y (eL a)*z (eR b):ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [c.cutMatrix_reindex]
    _ = (∑ a : {i // i ∈ J} × Fin P.dim, ∑ b : {j // j ∉ J} × Fin P.dim,
        c.cutCoefficient J a b*y (eL (.inr a))*z (eR b):ℝ) := by
      congr 1
      rw [Fintype.sum_sum_type]
      simp [extendedCutCoefficient]
    _ = (∑ p : ({i // i ∈ J} × Fin P.dim) × ({j // j ∉ J} × Fin P.dim),
        c.cutCoefficient J p.1 p.2*y (eL (.inr p.1))*z (eR p.2):ℝ) := by
      congr 1
      exact (Fintype.sum_prod_type (fun p : ({i // i ∈ J} × Fin P.dim) × ({j // j ∉ J} × Fin P.dim) =>
        c.cutCoefficient J p.1 p.2*y (eL (.inr p.1))*z (eR p.2))).symm
    _ = (∑ t : {e : OrderedEdge ι // edgeCrosses J e} × (Fin P.dim × Fin P.dim),
        c.cross t.1.1 t.2.1 t.2.2*x (some t.1.1.1.1) t.2.1*x (some t.1.1.1.2) t.2.2:ℝ) := by
      congr 1
      have hh := eC.sum_comp (fun p => c.cutCoefficient J p.1 p.2*y (eL (.inr p.1))*z (eR p.2))
      rw [← hh]
      exact Finset.sum_congr rfl (fun t _ => c.cutCoordinate_term J y z t)
    _ = (∑ e : {e : OrderedEdge ι // edgeCrosses J e}, c.numericCrossTerm e.1 x:ℝ) := by
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type,RealStarCoefficients.numericCrossTerm]
    _ = _ := by
      congr 1
      change _ = ∑ e : OrderedEdge ι, if edgeCrosses J e then c.numericCrossTerm e x else 0
      calc
        _ = ∑ e : {e : OrderedEdge ι // edgeCrosses J e},
            if edgeCrosses J e.1 then c.numericCrossTerm e.1 x else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          rw [ite_eq_left e.2]
        _ = _ := sum_subtype_of_zero_off (edgeCrosses J)
          (fun e => if edgeCrosses J e then c.numericCrossTerm e x else 0)
          (fun e he => by rw [ite_eq_right he])

end EllipticLaw
