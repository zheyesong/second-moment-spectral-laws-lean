module

public import EllipticLaw.Appendix.IndependentBlockLogSobolev
public import EllipticLaw.Appendix.ProductMGFIteration

/-! # Unpacking the Euclidean tensorized law into independent coordinate blocks -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem euclideanSplit_norm_square {n m : ℕ} (x : Coordinates (n + m)) :
    ‖((euclideanAppend n m).symm x).1‖ ^ 2 + ‖((euclideanAppend n m).symm x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  change ‖(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) x).1‖ ^ 2 +
    ‖(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) x).2‖ ^ 2 = ‖x‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp only [euclideanSplit_left, euclideanSplit_right]

def euclideanUnpack (d : ℕ) : (k : ℕ) → Coordinates (euclideanBlockDimension d k) → Fin k → Coordinates d
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x => Fin.cons ((euclideanAppend (euclideanBlockDimension d k) d).symm x).2
      (euclideanUnpack d k ((euclideanAppend (euclideanBlockDimension d k) d).symm x).1)

theorem euclideanUnpack_add (d k : ℕ) (x y : Coordinates (euclideanBlockDimension d k)) :
    euclideanUnpack d k (x + y) = euclideanUnpack d k x + euclideanUnpack d k y := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [euclideanUnpack, map_add]
    · simp only [euclideanUnpack, map_add, Prod.fst_add, Fin.cons_succ, Pi.add_apply]
      exact congrFun (ih _ _) j

theorem euclideanUnpack_smul (d k : ℕ) (c : ℝ) (x : Coordinates (euclideanBlockDimension d k)) :
    euclideanUnpack d k (c • x) = c • euclideanUnpack d k x := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [euclideanUnpack, map_smul]
    · simp only [euclideanUnpack, map_smul, Prod.smul_fst, Fin.cons_succ, Pi.smul_apply]
      exact congrFun (ih _) j

def euclideanUnpackLinear (d k : ℕ) :
    Coordinates (euclideanBlockDimension d k) →ₗ[ℝ] (Fin k → Coordinates d) where
  toFun := euclideanUnpack d k
  map_add' := euclideanUnpack_add d k
  map_smul' := euclideanUnpack_smul d k

theorem euclideanUnpack_continuous (d k : ℕ) : Continuous (euclideanUnpack d k) :=
  (euclideanUnpackLinear d k).continuous_of_finiteDimensional

theorem euclideanUnpack_norm_square (d k : ℕ) (x : Coordinates (euclideanBlockDimension d k)) :
    (∑ i, ‖euclideanUnpack d k x i‖ ^ 2) = ‖x‖ ^ 2 := by
  induction k with
  | zero =>
    change Coordinates 0 at x
    have hx : x = 0 := by ext i; exact Fin.elim0 i
    rw [hx]
    simp [euclideanUnpack, euclideanBlockDimension]
  | succ k ih =>
    simp only [euclideanUnpack, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih]
    rw [add_comm]
    exact euclideanSplit_norm_square x

theorem euclideanUnpack_measurePreserving {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (euclideanUnpack d k) (euclideanBlockLaw μ k)
      (Measure.pi (fun _ : Fin k => μ)) := by
  induction k with
  | zero =>
    refine ⟨(euclideanUnpack_continuous d 0).measurable, ?_⟩
    rw [euclideanBlockLaw, Measure.map_dirac' (euclideanUnpack_continuous d 0).measurable,
      Measure.pi_of_empty]
    congr 1
  | succ k ih =>
    have hs := (euclideanAppend_measurePreserving (euclideanBlockLaw μ k) μ).symm
      (euclideanAppend (euclideanBlockDimension d k) d).toHomeomorph.toMeasurableEquiv
    have hp := ih.prod (MeasurePreserving.id μ)
    have hh := (iidPrefixCons_measurePreserving μ k).comp (hp.comp hs)
    simpa only [euclideanBlockLaw, euclideanBlockDimension, Function.comp_def,
      iidPrefixCons, iidPrefixMeasure, euclideanUnpack, Prod.map_apply] using! hh

end EllipticLaw
