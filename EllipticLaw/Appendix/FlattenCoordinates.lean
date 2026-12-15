module

public import EllipticLaw.Appendix.IndependentCoordinateSmallBall

/-! # Flattening independent support blocks into one Euclidean coordinate vector -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev blockCoordinateCount {ι : Type*} [Fintype ι] (d : ι → ℕ) :=
  Fintype.card ((i : ι) × Fin (d i))

def flattenCoordinateBlocks {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (x : (i : ι) → Coordinates (d i)) : Coordinates (blockCoordinateCount d) :=
  WithLp.toLp 2 (fun k => x ((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).1
    ((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).2)

def unflattenCoordinateBlocks {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (y : Coordinates (blockCoordinateCount d)) (i : ι) : Coordinates (d i) :=
  WithLp.toLp 2 (fun j => y (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩))

theorem flattenCoordinateBlocks_apply {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (x : (i : ι) → Coordinates (d i)) (k : Fin (blockCoordinateCount d)) :
    flattenCoordinateBlocks d x k = x ((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).1
      ((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).2 := rfl

theorem unflattenCoordinateBlocks_apply {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (y : Coordinates (blockCoordinateCount d)) (i : ι) (j : Fin (d i)) :
    unflattenCoordinateBlocks d y i j = y (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩) := rfl

theorem unflatten_flatten_coordinates {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (x : (i : ι) → Coordinates (d i)) : unflattenCoordinateBlocks d (flattenCoordinateBlocks d x) = x := by
  funext i
  ext j
  exact congrArg (fun p : (i : ι) × Fin (d i) => x p.1 p.2)
    ((Fintype.equivFin ((i : ι) × Fin (d i))).symm_apply_apply ⟨i,j⟩)

theorem flatten_unflatten_coordinates {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (y : Coordinates (blockCoordinateCount d)) : flattenCoordinateBlocks d (unflattenCoordinateBlocks d y) = y := by
  ext k
  change y (Fintype.equivFin ((i : ι) × Fin (d i))
    ⟨((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).1,
      ((Fintype.equivFin ((i : ι) × Fin (d i))).symm k).2⟩) = y k
  rw [Sigma.eta]
  exact congrArg (fun k => y k) ((Fintype.equivFin ((i : ι) × Fin (d i))).apply_symm_apply k)

theorem measurable_flattenCoordinateBlocks {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Measurable (flattenCoordinateBlocks d) := by
  apply (PiLp.volume_preserving_toLp (Fin (blockCoordinateCount d))).measurable.comp
  apply measurable_pi_iff.mpr
  intro k
  fun_prop

theorem measurable_unflattenCoordinateBlocks {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Measurable (unflattenCoordinateBlocks d) := by
  apply measurable_pi_iff.mpr
  intro i
  apply (PiLp.volume_preserving_toLp (Fin (d i))).measurable.comp
  apply measurable_pi_iff.mpr
  intro j
  fun_prop

def flattenCoordinateBlocksEquiv {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    ((i : ι) → Coordinates (d i)) ≃ᵐ Coordinates (blockCoordinateCount d) where
  toFun := flattenCoordinateBlocks d
  invFun := unflattenCoordinateBlocks d
  left_inv := unflatten_flatten_coordinates d
  right_inv := flatten_unflatten_coordinates d
  measurable_toFun := measurable_flattenCoordinateBlocks d
  measurable_invFun := measurable_unflattenCoordinateBlocks d

theorem flattened_coefficientEnergy {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : Fin (blockCoordinateCount d) → ℂ) :
    (∑ i, coefficientEnergy (fun j => a (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩))) =
      coefficientEnergy a := by
  simp only [coefficientEnergy]
  calc
    _ = ∑ p : (i : ι) × Fin (d i), ‖a (Fintype.equivFin ((i : ι) × Fin (d i)) p)‖^2 :=
      (Fintype.sum_sigma _).symm
    _ = _ := (Fintype.equivFin ((i : ι) × Fin (d i))).sum_comp (fun k => ‖a k‖^2)

theorem flattened_coordinateLinearForm {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : Fin (blockCoordinateCount d) → ℂ) (x : (i : ι) → Coordinates (d i)) :
    coordinateLinearForm a (fun k => flattenCoordinateBlocks d x k) =
      ∑ i, coordinateLinearForm
        (fun j => a (Fintype.equivFin ((i : ι) × Fin (d i)) ⟨i,j⟩)) (fun j => x i j) := by
  let e := Fintype.equivFin ((i : ι) × Fin (d i))
  have hf : ∀ p : (i : ι) × Fin (d i), flattenCoordinateBlocks d x (e p) = x p.1 p.2 := by
    intro p
    exact congrArg (fun q : (i : ι) × Fin (d i) => x q.1 q.2) (e.symm_apply_apply p)
  simp only [coordinateLinearForm]
  calc
    _ = ∑ p : (i : ι) × Fin (d i), a (e p) * (flattenCoordinateBlocks d x (e p) : ℂ) :=
      (e.sum_comp (fun k => a k * (flattenCoordinateBlocks d x k : ℂ))).symm
    _ = ∑ p : (i : ι) × Fin (d i), a (e p) * (x p.1 p.2 : ℂ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hf]
    _ = _ := Fintype.sum_sigma _

end EllipticLaw
