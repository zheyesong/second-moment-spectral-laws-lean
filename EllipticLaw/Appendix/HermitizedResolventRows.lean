module

public import EllipticLaw.Appendix.Hermitization

/-! # Exact row equations for the finite Hermitized resolvent -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitization_resolvent_upper_row (A : Matrix ι ι ℂ) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    (i : ι) (q : ι ⊕ ι) :
    (∑ j, A i j*hermitianResolvent (hermitization A) ξ (Sum.inr j) q)-
      ξ*hermitianResolvent (hermitization A) ξ (Sum.inl i) q =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q := by
  have hh := congrArg (fun B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => B (Sum.inl i) q)
    (mul_hermitianResolvent (hermitization A) (hermitization_isHermitian A) hξ)
  rw [hermitization_shift_blocks] at hh
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
  simpa only [neg_mul,Finset.sum_neg_distrib,neg_add_eq_sub,Matrix.one_apply] using! hh

theorem hermitization_resolvent_lower_row (A : Matrix ι ι ℂ) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    (i : ι) (q : ι ⊕ ι) :
    (∑ j, conj (A j i)*hermitianResolvent (hermitization A) ξ (Sum.inl j) q)-
      ξ*hermitianResolvent (hermitization A) ξ (Sum.inr i) q =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q := by
  have hh := congrArg (fun B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => B (Sum.inr i) q)
    (mul_hermitianResolvent (hermitization A) (hermitization_isHermitian A) hξ)
  rw [hermitization_shift_blocks] at hh
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
  simpa only [neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,Matrix.one_apply,Complex.star_def] using! hh

theorem shifted_hermitization_resolvent_upper_row (X : Matrix ι ι ℂ) (z : ℂ)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) (i : ι) (q : ι ⊕ ι) :
    z*hermitianResolvent (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inr i) q-
      ξ*hermitianResolvent (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inl i) q+
      (∑ j, (-X i j)*hermitianResolvent (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inr j) q) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q := by
  have hh := hermitization_resolvent_upper_row (Matrix.scalar ι z-X) hξ i q
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,sub_mul,
    Finset.sum_sub_distrib,mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
  simpa only [neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc,add_comm,add_left_comm,Matrix.scalar_apply] using! hh

theorem shifted_hermitization_resolvent_lower_row (X : Matrix ι ι ℂ) (z : ℂ)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) (i : ι) (q : ι ⊕ ι) :
    (conj z)*hermitianResolvent (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inl i) q-
      ξ*hermitianResolvent (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inr i) q+
      (∑ j, (-conj (X j i))*hermitianResolvent
        (hermitization (Matrix.scalar ι z-X)) ξ (Sum.inl j) q) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q := by
  have hh := hermitization_resolvent_lower_row (Matrix.scalar ι z-X) hξ i q
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,map_sub,
    apply_ite (conj),map_zero,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  simpa only [neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc,add_comm,add_left_comm,Matrix.scalar_apply] using! hh

end EllipticLaw
