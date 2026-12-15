module

public import EllipticLaw.Appendix.CovariancePositivity

/-! # Appendix A.5: quantitative positivity and perturbation bounds for real covariance matrices -/

@[expose] public section

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace EllipticLaw

variable {d : ℕ} [NeZero d]

set_option backward.isDefEq.respectTransparency false

theorem covariance_posDef_gap (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) :
    ∃ ell : ℝ, 0 < ell ∧ ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ := by
  obtain ⟨ell, hell, hle⟩ := (CFC.exists_pos_algebraMap_le_iff Γ
    (isHermitian_iff_isSelfAdjoint.mp hΓ.isHermitian)).mpr
    (fun _ hx => hΓ.isStrictlyPositive.spectrum_pos hx)
  exact ⟨ell, hell, by simpa only [Algebra.algebraMap_eq_smul_one] using hle⟩

theorem symmetric_matrix_le_norm (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    A ≤ ‖A‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h : A ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) ‖A‖ :=
    le_algebraMap_of_spectrum_le (fun x hx => (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx))
      (isHermitian_iff_isSelfAdjoint.mp hA)
  simpa only [Algebra.algebraMap_eq_smul_one] using h

theorem symmetric_matrix_neg_norm_le (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (-‖A‖) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A := by
  have h := symmetric_matrix_le_norm (-A) hA.neg
  simpa only [norm_neg, neg_smul, neg_neg] using neg_le_neg h

theorem covariance_perturbation_gap (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.IsHermitian) (hm : Γm.IsHermitian) {ell : ℝ}
    (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    (ell - ‖Γm - Γ‖) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γm := by
  have h := add_le_add hgap (symmetric_matrix_neg_norm_le (Γm - Γ) (hm.sub hΓ))
  convert h using 1 <;> module

omit [NeZero d] in
theorem covariance_posDef_of_gap (Γ : Matrix (Fin d) (Fin d) ℝ) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) : Γ.PosDef := by
  have h := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hell |>.add_posSemidef hgap
  convert h using 1
  module

theorem covariance_posDef_of_nearby (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.IsHermitian) (hm : Γm.IsHermitian) {ell : ℝ}
    (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) (hnear : ‖Γm - Γ‖ < ell) : Γm.PosDef :=
  covariance_posDef_of_gap Γm (sub_pos.mpr hnear) (covariance_perturbation_gap Γ Γm hΓ hm hgap)

end EllipticLaw
