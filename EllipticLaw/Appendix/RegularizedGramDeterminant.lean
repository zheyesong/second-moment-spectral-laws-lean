module

public import EllipticLaw.Basic

/-! # The concrete positive Gram regularization used for the determinant

Unitary diagonalization proves the exact shifted eigenvalue product and the
determinant domination, including singular matrices.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_unitary_conjugation (U : Matrix.unitaryGroup ι ℂ) (B : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U B).det = B.det := by
  have hU : (U : Matrix ι ι ℂ).det * (star U : Matrix ι ι ℂ).det = 1 := by
    have hh := congrArg Matrix.det (Unitary.coe_mul_star_self U)
    simpa only [Matrix.det_mul, Matrix.det_one] using! hh
  rw [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  calc
    _ = ((U : Matrix ι ι ℂ).det * (star U : Matrix ι ι ℂ).det) * B.det := by ring
    _ = B.det := by rw [hU, one_mul]

theorem hermitian_shift_det_formula (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (c : ℝ) :
    (H + (c : ℂ) • (1 : Matrix ι ι ℂ)).det = ∏ i, ((hH.eigenvalues i + c : ℝ) : ℂ) := by
  let Φ := Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
  have hd : Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have he : H + (c : ℂ) • (1 : Matrix ι ι ℂ) =
      Φ (Matrix.diagonal (fun i => ((hH.eigenvalues i + c : ℝ) : ℂ))) := by
    rw [hd]
    have hspec : H = Φ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) := hH.spectral_theorem
    calc
      _ = Φ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) + (c : ℂ) • (1 : Matrix ι ι ℂ) :=
        congrArg (fun B : Matrix ι ι ℂ => B + (c : ℂ) • (1 : Matrix ι ι ℂ)) hspec
      _ = _ := by rw [map_add, map_smul, map_one]
  rw [he, det_unitary_conjugation, Matrix.det_diagonal]

def regularizedGram (A : Matrix ι ι ℂ) (η : ℝ) : Matrix ι ι ℂ :=
  Aᴴ * A + (η ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)

theorem regularizedGram_norm_det_formula (A : Matrix ι ι ℂ) (η : ℝ) :
    ‖(regularizedGram A η).det‖ =
      ∏ i, ((Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i + η ^ 2) := by
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  rw [regularizedGram, ← Complex.ofReal_pow, hermitian_shift_det_formula _ hG.isHermitian, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact RCLike.norm_of_nonneg (add_nonneg (hG.eigenvalues_nonneg i) (sq_nonneg η))

theorem regularizedGram_norm_det_pos (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    0 < ‖(regularizedGram A η).det‖ := by
  rw [regularizedGram_norm_det_formula]
  apply Finset.prod_pos
  intro i _
  exact add_pos_of_nonneg_of_pos
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) (sq_pos_of_pos hη)

theorem det_norm_square_le_regularizedGram_det (A : Matrix ι ι ℂ) (η : ℝ) :
    ‖A.det‖ ^ 2 ≤ ‖(regularizedGram A η).det‖ := by
  let hG := Matrix.posSemidef_conjTranspose_mul_self A
  have hGnorm : ‖(Aᴴ * A).det‖ = ∏ i, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues, norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact RCLike.norm_of_nonneg (hG.eigenvalues_nonneg i)
  have hdet : ‖(Aᴴ * A).det‖ = ‖A.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, pow_two]
  rw [← hdet, hGnorm, regularizedGram_norm_det_formula]
  exact Finset.prod_le_prod₀ (fun i _ => hG.eigenvalues_nonneg i)
    (fun i _ => le_add_of_nonneg_right (sq_nonneg η))

end EllipticLaw
