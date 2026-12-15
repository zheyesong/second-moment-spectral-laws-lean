module

public import EllipticLaw.Appendix.MatrixOperatorEntryBounds

/-! # Summing resolvent errors against a stochastic variance profile -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_row_sqrt_sum_le {S : Profile ι} (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε) (i : ι) :
    (∑ j, S i j*Real.sqrt (S i j)) ≤ Real.sqrt ε := by
  calc
    _ ≤ ∑ j, S i j*Real.sqrt ε := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbound i j)) (hS.nonneg i j)
    _ = _ := by rw [← Finset.sum_mul,hS.row_sum,one_mul]

theorem weighted_product_sum_le {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (s x y : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, s i ≤ ε)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx2 : (∑ i, (x i)^2) ≤ L) (hy2 : (∑ i, (y i)^2) ≤ L) :
    (∑ i, s i*x i*y i) ≤ ε*L := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hprod : (∑ i, (x i)^2)*(∑ i, (y i)^2) ≤ L^2 := by
    exact (mul_le_mul hx2 hy2 (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hL).trans_eq (by ring)
  have hxy : (∑ i, x i*y i) ≤ L := by
    have hh := hcs.trans hprod
    exact (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hy i))) hL).mp hh
  calc
    _ ≤ ∑ i, ε*(x i*y i) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ = s i*(x i*y i) := by ring
        _ ≤ ε*(x i*y i) := mul_le_mul_of_nonneg_right (hb i) (mul_nonneg (hx i) (hy i))
    _ = ε*(∑ i, x i*y i) := by rw [Finset.mul_sum]
    _ ≤ ε*L := mul_le_mul_of_nonneg_left hxy hε

theorem hermitianResolvent_half_column_square_sum
    (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (j : ι ⊕ ι) (upper : Bool) :
    (∑ i, ‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) j‖^2) ≤
      1/ξ.im^2 := by
  have hh := hermitianResolvent_column_square_sum H hH hξ j
  rw [Fintype.sum_sum_type] at hh
  cases upper
  · simp only [Bool.false_eq_true,ite_false]
    have h0 : 0 ≤ ∑ i, ‖hermitianResolvent H ξ (Sum.inl i) j‖^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith
  · simp only [ite_true]
    have h0 : 0 ≤ ∑ i, ‖hermitianResolvent H ξ (Sum.inr i) j‖^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith

theorem weighted_resolvent_half_columns
    (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) (upper lower : Bool)
    (s : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, s i ≤ ε) :
    (∑ i, s i*‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a‖*
      ‖hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b‖) ≤ ε/ξ.im^2 := by
  have hh := weighted_product_sum_le hε (show 0 ≤ 1/ξ.im^2 by positivity) s
    (fun i => ‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a‖)
    (fun i => ‖hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b‖)
    hs hb (fun i => norm_nonneg _) (fun i => norm_nonneg _)
    (hermitianResolvent_half_column_square_sum H hH hξ a upper)
    (hermitianResolvent_half_column_square_sum H hH hξ b lower)
  exact hh.trans_eq (by ring)

end EllipticLaw
