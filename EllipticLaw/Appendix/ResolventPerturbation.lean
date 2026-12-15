module

public import EllipticLaw.Appendix.HermitianResolventCalculus

/-! # Exact Hermitian resolvent perturbation and quadratic error

These identities give the finite block-removal expansion without a Taylor
remainder or assumptions on the size of the matrix.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitianResolvent_matrix_identity (H T : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hT : T.IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    hermitianResolvent H ξ - hermitianResolvent T ξ =
      -(hermitianResolvent T ξ * (H-T) * hermitianResolvent H ξ) := by
  have he : hermitianResolvent T ξ * ((T-ξ • 1)-(H-ξ • 1)) * hermitianResolvent H ξ =
      hermitianResolvent H ξ-hermitianResolvent T ξ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hermitianResolvent_mul T hT hξ,
      Matrix.one_mul,Matrix.mul_assoc,mul_hermitianResolvent H hH hξ,Matrix.mul_one]
  have hd : (T-ξ • 1)-(H-ξ • 1) = -(H-T) := by module
  rw [hd,Matrix.mul_neg,Matrix.neg_mul] at he
  exact he.symm

theorem hermitianResolvent_perturbation_identity (H E : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hE : E.IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    hermitianResolvent (H+E) ξ-hermitianResolvent H ξ =
      -(hermitianResolvent H ξ*E*hermitianResolvent (H+E) ξ) := by
  simpa only [add_sub_cancel_left] using
    hermitianResolvent_matrix_identity (H+E) H (hH.add hE) hH hξ

theorem hermitianResolvent_perturbation_bound (H E : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hE : E.IsHermitian) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖hermitianResolvent (H+E) ξ-hermitianResolvent H ξ‖ ≤ ‖E‖/ξ.im^2 := by
  rw [hermitianResolvent_perturbation_identity H E hH hE hξ.ne',norm_neg]
  have hh := (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hermitianResolvent_norm_le H hH hξ) (norm_nonneg E)))
    (hermitianResolvent_norm_le (H+E) (hH.add hE) hξ) (norm_nonneg _) (by positivity))
  exact hh.trans_eq (by ring)

theorem hermitianResolvent_quadratic_identity (H E : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hE : E.IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    hermitianResolvent (H+E) ξ-hermitianResolvent H ξ+
      hermitianResolvent H ξ*E*hermitianResolvent H ξ =
      hermitianResolvent H ξ*E*hermitianResolvent H ξ*E*hermitianResolvent (H+E) ξ := by
  have hh := hermitianResolvent_perturbation_identity H E hH hE hξ
  calc
    _ = -(hermitianResolvent H ξ*E*hermitianResolvent (H+E) ξ)+
        hermitianResolvent H ξ*E*hermitianResolvent H ξ := by rw [hh]
    _ = hermitianResolvent H ξ*E*(hermitianResolvent H ξ-hermitianResolvent (H+E) ξ) := by
      noncomm_ring
    _ = hermitianResolvent H ξ*E*(-(hermitianResolvent (H+E) ξ-hermitianResolvent H ξ)) := by
      rw [neg_sub]
    _ = _ := by rw [hh,neg_neg]; noncomm_ring

theorem hermitianResolvent_quadratic_bound (H E : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hE : E.IsHermitian) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖hermitianResolvent (H+E) ξ-hermitianResolvent H ξ+
      hermitianResolvent H ξ*E*hermitianResolvent H ξ‖ ≤ ‖E‖^2/ξ.im^3 := by
  rw [hermitianResolvent_quadratic_identity H E hH hE hξ.ne']
  have hR := hermitianResolvent_norm_le H hH hξ
  have hT := hermitianResolvent_norm_le (H+E) (hH.add hE) hξ
  calc
    _ ≤ ‖hermitianResolvent H ξ‖*‖E‖*‖hermitianResolvent H ξ‖*‖E‖*
        ‖hermitianResolvent (H+E) ξ‖ := by
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ (1/ξ.im)*‖E‖*(1/ξ.im)*‖E‖*(1/ξ.im) := by gcongr
    _ = _ := by ring

theorem hermitianResolvent_sandwich_perturbation (H E B : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hE : E.IsHermitian) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖hermitianResolvent (H+E) ξ*B*hermitianResolvent (H+E) ξ-
      hermitianResolvent H ξ*B*hermitianResolvent H ξ‖ ≤
        2*‖B‖*‖E‖/ξ.im^3 := by
  let R := hermitianResolvent (H+E) ξ
  let T := hermitianResolvent H ξ
  have hd : R*B*R-T*B*T = (R-T)*B*R+T*B*(R-T) := by noncomm_ring
  rw [hd]
  have hR : ‖R‖ ≤ 1/ξ.im := hermitianResolvent_norm_le _ (hH.add hE) hξ
  have hT : ‖T‖ ≤ 1/ξ.im := hermitianResolvent_norm_le _ hH hξ
  have hdiff : ‖R-T‖ ≤ ‖E‖/ξ.im^2 := hermitianResolvent_perturbation_bound H E hH hE hξ
  calc
    _ ≤ ‖(R-T)*B*R‖+‖T*B*(R-T)‖ := norm_add_le _ _
    _ ≤ ‖R-T‖*‖B‖*‖R‖+‖T‖*‖B‖*‖R-T‖ := by
      gcongr <;> exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖E‖/ξ.im^2)*‖B‖*(1/ξ.im)+(1/ξ.im)*‖B‖*(‖E‖/ξ.im^2) := by gcongr
    _ = _ := by ring

end EllipticLaw
