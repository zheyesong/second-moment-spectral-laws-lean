module

public import EllipticLaw.Appendix.HermitianResolvent
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # Holomorphy and matrix differentials of Hermitian resolvents -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ring_inverse_neg_eq {R : Type*} [Ring R] (a : R) : Ring.inverse (-a) = -Ring.inverse a := by
  by_cases ha : IsUnit a
  · calc
      Ring.inverse (-a) = Ring.inverse (-a)*((-a)*(-Ring.inverse a)) := by
        rw [neg_mul_neg,Ring.mul_inverse_cancel a ha,mul_one]
      _ = (Ring.inverse (-a)*(-a))*(-Ring.inverse a) := (mul_assoc _ _ _).symm
      _ = -Ring.inverse a := by rw [Ring.inverse_mul_cancel (-a) ha.neg,one_mul]
  · have hn : ¬ IsUnit (-a) := by intro h; exact ha (by simpa using h.neg)
    rw [Ring.inverse_non_unit _ ha,Ring.inverse_non_unit _ hn,neg_zero]

theorem hermitianResolvent_eq_neg_resolvent (H : Matrix ι ι ℂ) (ξ : ℂ)
    [Fintype ι] [DecidableEq ι] : hermitianResolvent H ξ = -resolvent H ξ := by
  unfold hermitianResolvent resolvent
  rw [Matrix.nonsing_inv_eq_ringInverse,Algebra.algebraMap_eq_smul_one]
  have he : ξ • (1 : Matrix ι ι ℂ)-H = -(H-ξ • 1) := by abel
  rw [he,ring_inverse_neg_eq,neg_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_mem_resolventSet (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : ξ ∈ resolventSet ℂ H := by
  have hh := (hermitian_shift_isUnit H hH hξ).neg
  simpa only [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one,neg_sub] using hh

theorem hasDerivAt_hermitianResolvent (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    HasDerivAt (hermitianResolvent H) (hermitianResolvent H ξ^2) ξ := by
  have hh := (spectrum.hasDerivAt_resolvent_const_left (hermitian_mem_resolventSet H hH hξ)).neg
  have he : hermitianResolvent H = fun ξ => -resolvent H ξ :=
    funext (fun ξ => hermitianResolvent_eq_neg_resolvent H ξ)
  rw [he]
  simpa only [neg_neg,neg_sq] using! hh

def hermitianResolventDifferential (H : Matrix ι ι ℂ) (ξ : ℂ) :
    (Matrix ι ι ℂ) →L[ℂ] Matrix ι ι ℂ :=
  -ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (hermitianResolvent H ξ) (hermitianResolvent H ξ)

@[simp] theorem hermitianResolventDifferential_apply (H E : Matrix ι ι ℂ) (ξ : ℂ) :
    hermitianResolventDifferential H ξ E = -hermitianResolvent H ξ*E*hermitianResolvent H ξ := by
  simp only [hermitianResolventDifferential,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,neg_mul]

theorem hasFDerivAt_hermitianResolvent_matrix (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    HasFDerivAt (fun H => hermitianResolvent H ξ) (hermitianResolventDifferential H ξ) H := by
  have hh := (spectrum.hasFDerivAt_resolvent (hermitian_mem_resolventSet H hH hξ)).neg
  have he : (fun H : Matrix ι ι ℂ => hermitianResolvent H ξ) = fun H => -resolvent H ξ :=
    funext (fun H => hermitianResolvent_eq_neg_resolvent H ξ)
  rw [he]
  convert! hh using 1
  ext E
  simp only [hermitianResolventDifferential,hermitianResolvent_eq_neg_resolvent,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

theorem hermitianResolventDifferential_norm_bound (H E : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖hermitianResolventDifferential H ξ E‖ ≤ ‖E‖/ξ.im^2 := by
  rw [hermitianResolventDifferential_apply]
  have hR := hermitianResolvent_norm_le H hH hξ
  have hh : ‖-hermitianResolvent H ξ*E‖ ≤ (1/ξ.im)*‖E‖ := by
    apply (norm_mul_le _ _).trans
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  exact ((norm_mul_le _ _).trans (mul_le_mul hh hR (norm_nonneg _) (by positivity))).trans_eq (by ring)

end EllipticLaw
