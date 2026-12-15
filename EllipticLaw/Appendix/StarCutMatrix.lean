module

public import EllipticLaw.Appendix.StarCutIndices
public import EllipticLaw.Appendix.WeightedCoefficientEnergySmallBall

/-! # The actual cut matrix and its exact retained cross coefficient energy -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def RealStarCoefficients.cutCoefficient (c : RealStarCoefficients P D ι) (J : Finset ι)
    (a : {i // i ∈ J} × Fin P.dim) (b : {j // j ∉ J} × Fin P.dim) : ℝ :=
  let t := (cutCoordinateEquiv J P.dim).symm (a,b)
  c.cross t.1.1 t.2.1 t.2.2

def RealStarCoefficients.extendedCutCoefficient (c : RealStarCoefficients P D ι) (J : Finset ι) :
    StarCutLeftIndex P D J → StarCutRightIndex P J → ℝ
  | .inl _,_ => 0
  | .inr a,b => c.cutCoefficient J a b

def RealStarCoefficients.cutMatrix (c : RealStarCoefficients P D ι) (J : Finset ι) :
    Matrix (Fin (blockCoordinateCount (fun b : {b : Option ι // b ∈ starCutBlocks J} => starNumericDimension P D b.1)))
      (Fin (blockCoordinateCount (fun b : {b : Option ι // b ∉ starCutBlocks J} => starNumericDimension P D b.1))) ℂ :=
  fun i j => (c.extendedCutCoefficient J ((starCutLeftFinEquiv P D J).symm i)
    ((starCutRightFinEquiv P D J).symm j) : ℂ)

theorem RealStarCoefficients.cutCoefficient_reindex (c : RealStarCoefficients P D ι) (J : Finset ι)
    (t : {e : OrderedEdge ι // edgeCrosses J e} × (Fin P.dim × Fin P.dim)) :
    c.cutCoefficient J ((cutCoordinateEquiv J P.dim) t).1 ((cutCoordinateEquiv J P.dim) t).2 =
      c.cross t.1.1 t.2.1 t.2.2 := by
  unfold cutCoefficient
  rw [Prod.mk.eta,Equiv.symm_apply_apply]

theorem RealStarCoefficients.cutMatrix_reindex (c : RealStarCoefficients P D ι) (J : Finset ι)
    (a : StarCutLeftIndex P D J) (b : StarCutRightIndex P J) :
    c.cutMatrix J (starCutLeftFinEquiv P D J a) (starCutRightFinEquiv P D J b) =
      (c.extendedCutCoefficient J a b:ℂ) := by
  unfold cutMatrix
  rw [(starCutLeftFinEquiv P D J).symm_apply_apply a,(starCutRightFinEquiv P D J).symm_apply_apply b]

theorem RealStarCoefficients.cutMatrix_energy (c : RealStarCoefficients P D ι) (J : Finset ι) :
    matrixRowEnergy (c.cutMatrix J) =
      ∑ e : OrderedEdge ι, if edgeCrosses J e then (∑ i, ∑ j, (c.cross e i j)^2) else 0 := by
  classical
  let eL := starCutLeftFinEquiv P D J
  let eR := starCutRightFinEquiv P D J
  let eC := cutCoordinateEquiv J P.dim
  change (∑ i, ∑ j, ‖c.cutMatrix J i j‖^2) = _
  calc
    _ = ∑ a : StarCutLeftIndex P D J, ∑ b : StarCutRightIndex P J, ‖c.cutMatrix J (eL a) (eR b)‖^2 := by
      rw [← eL.sum_comp (fun i => ∑ j, ‖c.cutMatrix J i j‖^2)]
      apply Finset.sum_congr rfl
      intro a _
      exact (eR.sum_comp (fun j => ‖c.cutMatrix J (eL a) j‖^2)).symm
    _ = ∑ a : StarCutLeftIndex P D J, ∑ b : StarCutRightIndex P J, (c.extendedCutCoefficient J a b)^2 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [c.cutMatrix_reindex,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ = ∑ a : {i // i ∈ J} × Fin P.dim, ∑ b : {j // j ∉ J} × Fin P.dim, (c.cutCoefficient J a b)^2 := by
      rw [Fintype.sum_sum_type]
      simp [extendedCutCoefficient]
    _ = ∑ p : ({i // i ∈ J} × Fin P.dim) × ({j // j ∉ J} × Fin P.dim), (c.cutCoefficient J p.1 p.2)^2 :=
      (Fintype.sum_prod_type (fun p : ({i // i ∈ J} × Fin P.dim) × ({j // j ∉ J} × Fin P.dim) =>
        (c.cutCoefficient J p.1 p.2)^2)).symm
    _ = ∑ t : {e : OrderedEdge ι // edgeCrosses J e} × (Fin P.dim × Fin P.dim),
        (c.cross t.1.1 t.2.1 t.2.2)^2 := by
      have hh := eC.sum_comp (fun p => (c.cutCoefficient J p.1 p.2)^2)
      rw [← hh]
      apply Finset.sum_congr rfl
      intro t _
      rw [c.cutCoefficient_reindex J t]
    _ = ∑ e : {e : OrderedEdge ι // edgeCrosses J e}, ∑ i, ∑ j, (c.cross e.1 i j)^2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      calc
        _ = ∑ e : {e : OrderedEdge ι // edgeCrosses J e},
            if edgeCrosses J e.1 then (∑ i, ∑ j, (c.cross e.1 i j)^2) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          rw [ite_eq_left e.2]
        _ = _ := sum_subtype_of_zero_off (edgeCrosses J)
          (fun e => if edgeCrosses J e then (∑ i, ∑ j, (c.cross e i j)^2) else 0)
          (fun e he => by rw [ite_eq_right he])

theorem RealStarCoefficients.exists_cutMatrix_energy (c : RealStarCoefficients P D ι) :
    ∃ J : Finset ι, c.crossEnergy/2 ≤ matrixRowEnergy (c.cutMatrix J) := by
  obtain ⟨J,hJ⟩ := exists_weighted_bipartition (fun e : OrderedEdge ι => ∑ i, ∑ j, (c.cross e i j)^2)
  refine ⟨J,?_⟩
  rw [c.cutMatrix_energy J]
  change c.crossEnergy/2 ≤ _
  change (1/2:ℝ)*c.crossEnergy ≤ _ at hJ
  linarith

end EllipticLaw
