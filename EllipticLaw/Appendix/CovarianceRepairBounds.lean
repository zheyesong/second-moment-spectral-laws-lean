module

public import EllipticLaw.Appendix.CovarianceGap
public import EllipticLaw.Appendix.Covariance

/-! # Appendix A.5: uniform positivity and boundedness of the corrective covariance -/

@[expose] public section

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace EllipticLaw

variable {d : ℕ} [NeZero d]

set_option backward.isDefEq.respectTransparency false

theorem covariance_repair_weight_pos {ell h : ℝ} (hell : 0 < ell) (hh : 0 < h) : 0 < 4 * h / ell := by positivity

theorem covariance_repair_weight_lt_one {ell h : ℝ} (hell : 0 < ell) (hh : h < ell / 4) : 4 * h / ell < 1 := by
  apply (div_lt_one hell).mpr
  linarith

omit [NeZero d] in
theorem covariance_correction_norm (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    {ell h : ℝ} (hell : 0 < ell) (hh : 0 < h) (hnorm : ‖Γm - Γ‖ = h) :
    ‖(4 * h / ell)⁻¹ • (Γ - Γm)‖ = ell / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (covariance_repair_weight_pos hell hh)), norm_sub_rev, hnorm]
  field_simp

omit [NeZero d] in
theorem repaired_covariance_symmetric (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.IsHermitian) (hm : Γm.IsHermitian) (ω : ℝ) : (repairCovariance Γ Γm ω).IsHermitian := by
  have hs : IsSelfAdjoint (ω⁻¹ : ℝ) := by simp [IsSelfAdjoint]
  exact hm.add (IsSelfAdjoint.smul hs (hΓ.sub hm))

theorem repaired_covariance_uniform_lower (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.IsHermitian) (hm : Γm.IsHermitian) {ell h : ℝ}
    (hell : 0 < ell) (hh : 0 < h) (hsmall : h ≤ ell / 4) (hnorm : ‖Γm - Γ‖ = h)
    (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    (ell / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ repairCovariance Γ Γm (4 * h / ell) := by
  have hmGap := covariance_perturbation_gap Γ Γm hΓ hm hgap
  rw [hnorm] at hmGap
  have hbase : (3 * ell / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γm := by
    apply (smul_le_smul_of_nonneg_right (by linarith : 3 * ell / 4 ≤ ell - h)
      (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).nonneg).trans hmGap
  have hnorm' : ‖repairCovariance Γ Γm (4 * h / ell) - Γm‖ = ell / 4 := by
    have he : repairCovariance Γ Γm (4 * h / ell) - Γm = (4 * h / ell)⁻¹ • (Γ - Γm) := by
      unfold repairCovariance
      abel
    rw [he, covariance_correction_norm Γ Γm hell hh hnorm]
  have h := covariance_perturbation_gap Γm (repairCovariance Γ Γm (4 * h / ell)) hm
    (repaired_covariance_symmetric Γ Γm hΓ hm _) hbase
  rw [hnorm'] at h
  convert h using 1
  congr 1
  ring

theorem repaired_covariance_posDef (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : Γ.IsHermitian) (hm : Γm.IsHermitian) {ell h : ℝ}
    (hell : 0 < ell) (hh : 0 < h) (hsmall : h ≤ ell / 4) (hnorm : ‖Γm - Γ‖ = h)
    (hgap : ell • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Γ) :
    (repairCovariance Γ Γm (4 * h / ell)).PosDef :=
  covariance_posDef_of_gap _ (by positivity) (repaired_covariance_uniform_lower Γ Γm hΓ hm hell hh hsmall hnorm hgap)

omit [NeZero d] in
theorem repaired_covariance_uniform_norm (Γ Γm : Matrix (Fin d) (Fin d) ℝ)
    {ell h : ℝ} (hell : 0 < ell) (hh : 0 < h) (hsmall : h ≤ ell / 4) (hnorm : ‖Γm - Γ‖ = h) :
    ‖repairCovariance Γ Γm (4 * h / ell)‖ ≤ ‖Γ‖ + ell / 2 := by
  have hbase : ‖Γm‖ ≤ ‖Γ‖ + h := by
    have he : Γm = Γ + (Γm - Γ) := by abel
    calc
      ‖Γm‖ = ‖Γ + (Γm - Γ)‖ := congrArg norm he
      _ ≤ ‖Γ‖ + ‖Γm - Γ‖ := norm_add_le _ _
      _ = _ := by rw [hnorm]
  have h := norm_add_le Γm ((4 * h / ell)⁻¹ • (Γ - Γm))
  rw [covariance_correction_norm Γ Γm hell hh hnorm] at h
  exact h.trans (by linarith)

end EllipticLaw
