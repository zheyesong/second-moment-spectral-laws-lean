module

public import EllipticLaw.Appendix.CovarianceCubeLaw
public import EllipticLaw.Appendix.CovarianceGap

/-! # Appendix A.5: uniform support and density bounds for the corrective laws -/

@[expose] public section

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal
open Matrix MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

theorem covariance_det_lower_of_gap (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef)
    {ell : ℝ} (hell : 0 < ell) (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    ell ^ d ≤ Γ.det := by
  have hmap : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) ell ≤ Γ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hgap
  have hspec := (algebraMap_le_iff_le_spectrum (R := ℝ) (a := Γ)
    (isHermitian_iff_isSelfAdjoint.mp hΓ.isHermitian)).mp hmap
  have heig (i : Fin d) : ell ≤ hΓ.isHermitian.eigenvalues i :=
    hspec _ (hΓ.isHermitian.eigenvalues_mem_spectrum_real i)
  rw [hΓ.isHermitian.det_eq_prod_eigenvalues]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin d => ell)
    (g := hΓ.isHermitian.eigenvalues) (fun _ _ => hell.le) (fun i _ => heig i)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, RCLike.ofReal_real_eq_id, id_eq] using h

theorem covariance_sqrt_det_lower_of_gap (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef)
    {ell : ℝ} (hell : 0 < ell) (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    Real.sqrt (ell ^ d) ≤ (CFC.sqrt Γ).det := by
  rw [hΓ.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hΓ.det_pos.le]
  simpa only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] using
    Real.sqrt_le_sqrt (covariance_det_lower_of_gap Γ hΓ hell hgap)

theorem covarianceCubeLaw_uniform_density (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef)
    {ell : ℝ} (hell : 0 < ell) (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    covarianceCubeLaw Γ ≤ ENNReal.ofReal ((Real.sqrt (ell ^ d))⁻¹) • volume := by
  apply (covarianceCubeLaw_density_bound Γ hΓ).trans
  have hpos : 0 < Real.sqrt (ell ^ d) := Real.sqrt_pos.mpr (pow_pos hell _)
  have hdet := covariance_sqrt_det_lower_of_gap Γ hΓ hell hgap
  have hc : |(CFC.sqrt Γ).det⁻¹| ≤ (Real.sqrt (ell ^ d))⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hpos.trans_le hdet))]
    exact inv_anti₀ hpos hdet
  intro T
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc) (show (0 : ℝ≥0∞) ≤ volume T from zero_le)

theorem covarianceCubeLaw_uniform_support (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosSemidef)
    {M : ℝ} (hM : ‖Γ‖ ≤ M) :
    ∀ᵐ x ∂covarianceCubeLaw Γ, ‖x‖ ≤ Real.sqrt M * (((d : ℝ) + 1) * Real.sqrt 3) := by
  filter_upwards [covarianceCubeLaw_norm_le Γ hΓ] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM) (by positivity))

end EllipticLaw
