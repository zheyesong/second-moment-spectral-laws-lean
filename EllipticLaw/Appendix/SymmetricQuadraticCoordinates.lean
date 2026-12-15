module

public import EllipticLaw.Appendix.DiagonalQuadraticSmallBall

/-! # Appendix A.3: symmetric quadratic forms in orthonormal eigenvector coordinates -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

theorem coordinates_finrank (d : ℕ) : Module.finrank ℝ (Coordinates d) = d := by
  simp [Coordinates]

def operatorQuadraticEnergy (T : Coordinates d →ₗ[ℝ] Coordinates d) (v : Coordinates d) : ℝ :=
  ‖v‖ ^ 2 + ∑ i, ‖T ((EuclideanSpace.basisFun (Fin d) ℝ) i)‖ ^ 2

def operatorQuadratic (T : Coordinates d →ₗ[ℝ] Coordinates d) (v : Coordinates d) (c : ℝ)
    (x : Coordinates d) : ℂ := ((inner ℝ (T x) x + inner ℝ v x + c : ℝ) : ℂ)

theorem symmetric_operator_energy_basis_invariant (T : Coordinates d →ₗ[ℝ] Coordinates d)
    (hT : T.IsSymmetric) (b : OrthonormalBasis (Fin d) ℝ (Coordinates d)) :
    (∑ i, ‖T (b i)‖ ^ 2) = ∑ j, ‖T ((EuclideanSpace.basisFun (Fin d) ℝ) j)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _ = ∑ i, ∑ j, ‖inner ℝ (e j) (T (b i))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (e.sum_sq_norm_inner_right _).symm
    _ = ∑ j, ∑ i, ‖inner ℝ (T (e j)) (b i)‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hT]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact b.sum_sq_norm_inner_left _

theorem symmetric_operator_eigenvalue_energy (T : Coordinates d →ₗ[ℝ] Coordinates d)
    (hT : T.IsSymmetric) :
    (∑ i : Fin d, (hT.eigenvalues (coordinates_finrank d) i) ^ 2) =
      ∑ j, ‖T ((EuclideanSpace.basisFun (Fin d) ℝ) j)‖ ^ 2 := by
  let b := hT.eigenvectorBasis (coordinates_finrank d)
  calc
    _ = ∑ i, ‖T (b i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hT.apply_eigenvectorBasis]
      have hb : ‖(hT.eigenvectorBasis (coordinates_finrank d)) i‖ = 1 := by
        exact (hT.eigenvectorBasis (coordinates_finrank d)).orthonormal.1 i
      simp only [norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq]
    _ = _ := symmetric_operator_energy_basis_invariant T hT b

theorem operatorQuadratic_eigenbasis (T : Coordinates d →ₗ[ℝ] Coordinates d)
    (hT : T.IsSymmetric) (v : Coordinates d) (c : ℝ) (x : Coordinates d) :
    operatorQuadratic T v c x =
      diagonalQuadraticForm
        (fun i => (hT.eigenvalues (coordinates_finrank d) i : ℂ))
        (fun i => ((hT.eigenvectorBasis (coordinates_finrank d)).repr v i : ℂ))
        (c : ℂ) (fun i => (hT.eigenvectorBasis (coordinates_finrank d)).repr x i) := by
  let b := hT.eigenvectorBasis (coordinates_finrank d)
  let lam := hT.eigenvalues (coordinates_finrank d)
  have hquad : inner ℝ (T x) x = ∑ i, lam i * (b.repr x i) ^ 2 := by
    rw [← b.repr.inner_map_map (T x) x]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [hT.eigenvectorBasis_apply_self_apply]
    dsimp only [b, lam]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hlin : inner ℝ v x = ∑ i, b.repr v i * b.repr x i := by
    rw [← b.repr.inner_map_map v x]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  unfold operatorQuadratic
  rw [hquad, hlin]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    diagonalQuadraticForm, Finset.sum_add_distrib]
  rfl

theorem operatorQuadratic_eigenbasis_energy (T : Coordinates d →ₗ[ℝ] Coordinates d)
    (hT : T.IsSymmetric) (v : Coordinates d) :
    coefficientEnergy (fun i => (hT.eigenvalues (coordinates_finrank d) i : ℂ)) +
      coefficientEnergy (fun i => ((hT.eigenvectorBasis (coordinates_finrank d)).repr v i : ℂ)) =
      operatorQuadraticEnergy T v := by
  rw [realCoordinate_coefficientEnergy]
  simp only [coefficientEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    LinearIsometryEquiv.norm_map, operatorQuadraticEnergy]
  rw [symmetric_operator_eigenvalue_energy]
  ring

end EllipticLaw
