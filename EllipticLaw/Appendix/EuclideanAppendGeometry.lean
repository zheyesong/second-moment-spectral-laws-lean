module

public import EllipticLaw.Model

/-! # Euclidean gradient energy under concatenation of two coordinate blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def euclideanAppend (n m : ℕ) : (Coordinates n × Coordinates m) ≃L[ℝ] Coordinates (n + m) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm

theorem euclideanSplit_left {n m : ℕ} (x : Coordinates (n + m)) (i : Fin n) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) x).1 i = x (i.castAdd m) := by
  rfl

theorem euclideanSplit_right {n m : ℕ} (x : Coordinates (n + m)) (i : Fin m) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m) x).2 i = x (i.natAdd n) := by
  rfl

theorem euclideanAppend_apply_castAdd {n m : ℕ} (p : Coordinates n × Coordinates m) (i : Fin n) :
    euclideanAppend n m p (i.castAdd m) = p.1 i := by
  have hh := congrArg (fun q : Coordinates n × Coordinates m => q.1 i)
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).apply_symm_apply p)
  rw [euclideanSplit_left] at hh
  exact hh

theorem euclideanAppend_apply_natAdd {n m : ℕ} (p : Coordinates n × Coordinates m) (i : Fin m) :
    euclideanAppend n m p (i.natAdd n) = p.2 i := by
  have hh := congrArg (fun q : Coordinates n × Coordinates m => q.2 i)
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).apply_symm_apply p)
  rw [euclideanSplit_right] at hh
  exact hh

theorem euclideanAppend_basis_left {n m : ℕ} (i : Fin n) :
    euclideanAppend n m ((EuclideanSpace.basisFun (Fin n) ℝ) i, 0) =
      (EuclideanSpace.basisFun (Fin (n + m)) ℝ) (i.castAdd m) := by
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [euclideanAppend_apply_castAdd, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Pi.single_apply]
    simp
  · intro k
    simp only [euclideanAppend_apply_natAdd, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Pi.single_apply]
    simp
    intro h
    have := congrArg Fin.val h
    have hi := i.isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

theorem euclideanAppend_basis_right {n m : ℕ} (i : Fin m) :
    euclideanAppend n m (0, (EuclideanSpace.basisFun (Fin m) ℝ) i) =
      (EuclideanSpace.basisFun (Fin (n + m)) ℝ) (i.natAdd n) := by
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [euclideanAppend_apply_castAdd, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Pi.single_apply]
    simp
    intro h
    have := congrArg Fin.val h
    have hk := k.isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · intro k
    simp only [euclideanAppend_apply_natAdd, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Pi.single_apply]
    simp

theorem euclideanAppend_dual_norm_square {n m : ℕ} (A : Coordinates (n + m) →L[ℝ] ℝ) :
    ‖A.comp ((euclideanAppend n m).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (Coordinates n) (Coordinates m)))‖ ^ 2 +
      ‖A.comp ((euclideanAppend n m).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Coordinates n) (Coordinates m)))‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_dual,
    (EuclideanSpace.basisFun (Fin m) ℝ).norm_dual,
    (EuclideanSpace.basisFun (Fin (n + m)) ℝ).norm_dual, Fin.sum_univ_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
    euclideanAppend_basis_left, euclideanAppend_basis_right]

end EllipticLaw
