module

public import EllipticLaw.Appendix.HermitianResolventCalculus
public import EllipticLaw.Appendix.MatrixOperatorFrobenius

/-! # Smoothness and directional second derivatives of finite resolvents -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ContDiff

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiffAt_hermitianResolvent_matrix (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (fun H : Matrix ι ι ℂ => hermitianResolvent H ξ) H := by
  have hu := hermitian_shift_isUnit H hH hξ
  have hi : ContDiffAt ℝ r Ring.inverse (H-ξ • 1) := by
    simpa only [hu.unit_spec] using contDiffAt_ringInverse ℝ (n := r) hu.unit
  have hs : ContDiffAt ℝ r (fun B : Matrix ι ι ℂ => B-ξ • 1) H := by fun_prop
  have hh := hi.comp H hs
  simpa only [Function.comp_def,hermitianResolvent,Matrix.nonsing_inv_eq_ringInverse] using! hh

theorem hermitian_real_line (H E : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hE : E.IsHermitian) (t : ℝ) : (H+t • E).IsHermitian :=
  hH.add (hE.smul (show IsSelfAdjoint t from rfl))

theorem hasDerivAt_hermitianResolvent_line (H E : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hE : E.IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => hermitianResolvent (H+t • E) ξ)
      (-hermitianResolvent (H+t • E) ξ*E*hermitianResolvent (H+t • E) ξ) t := by
  have hd := (hasFDerivAt_hermitianResolvent_matrix (H+t • E)
    (hermitian_real_line H E hH hE t) hξ).restrictScalars ℝ
  have hl : HasDerivAt (fun t : ℝ => H+t • E) E t := by
    simpa only [one_smul,id_eq] using! ((hasDerivAt_id t).smul_const E).const_add H
  have hh := hd.comp_hasDerivAt t hl
  simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
    hermitianResolventDifferential_apply] using! hh

theorem hasDerivAt_hermitianResolvent_mixed_line (H E K : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) (t : ℝ) :
    let R := hermitianResolvent (H+t • K) ξ
    HasDerivAt (fun t : ℝ => -hermitianResolvent (H+t • K) ξ*E*hermitianResolvent (H+t • K) ξ)
      (R*K*R*E*R+R*E*R*K*R) t := by
  intro R
  have hr := hasDerivAt_hermitianResolvent_line H K hH hK hξ t
  have hh := (hr.neg.mul_const E).mul hr
  convert! hh using 1
  dsimp only [R,Pi.mul_apply,Pi.neg_apply]
  noncomm_ring

theorem hermitianResolvent_mixed_norm_bound (H E K : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) :
    let R := hermitianResolvent H ξ
    ‖R*K*R*E*R+R*E*R*K*R‖ ≤ 2*‖E‖*‖K‖/ξ.im^3 := by
  intro R
  have hR : ‖R‖ ≤ 1/ξ.im := hermitianResolvent_norm_le H hH hξ
  have hword (E K : Matrix ι ι ℂ) : ‖R*K*R*E*R‖ ≤ ‖E‖*‖K‖/ξ.im^3 := by
    calc
      _ ≤ ‖R‖*‖K‖*‖R‖*‖E‖*‖R‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
            (norm_nonneg _))) (norm_nonneg _))
      _ ≤ (1/ξ.im)*‖K‖*(1/ξ.im)*‖E‖*(1/ξ.im) := by gcongr
      _ = _ := by ring
  have hh := (norm_add_le _ _).trans (add_le_add (hword E K) (hword K E))
  exact hh.trans_eq (by ring)

theorem hermitianResolvent_entry_differential_bound (H E : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : ι) :
    ‖hermitianResolventDifferential H ξ E i j‖^2 ≤ matrixFrobeniusSq E/ξ.im^4 := by
  have hh := (matrix_entry_norm_le_operator (hermitianResolventDifferential H ξ E) i j).trans
    (hermitianResolventDifferential_norm_bound H E hH hξ)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [div_pow,← pow_mul] at hs
  norm_num only [Nat.reduceMul] at hs
  exact hs.trans (div_le_div_of_nonneg_right (matrix_operator_norm_square_le_frobenius E) (by positivity))

end EllipticLaw
