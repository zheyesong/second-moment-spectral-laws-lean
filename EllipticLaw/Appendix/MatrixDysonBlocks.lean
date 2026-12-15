module

public import EllipticLaw.Appendix.ReciprocalMainKernel

/-! # Two-by-two vertex blocks and the elliptic covariance map -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def vertexIndex (i : ι) (a : Fin 2) : ι ⊕ ι := if a=0 then Sum.inl i else Sum.inr i

def vertexBlock (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (i j : ι) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => R (vertexIndex i a) (vertexIndex j b)

theorem finTwoMatrix_norm_le_of_entries (A : Matrix (Fin 2) (Fin 2) ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hA : ∀ a b, ‖A a b‖ ≤ L) : ‖A‖ ≤ 2*L := by
  have h00 := pow_le_pow_left₀ (norm_nonneg _) (hA 0 0) 2
  have h01 := pow_le_pow_left₀ (norm_nonneg _) (hA 0 1) 2
  have h10 := pow_le_pow_left₀ (norm_nonneg _) (hA 1 0) 2
  have h11 := pow_le_pow_left₀ (norm_nonneg _) (hA 1 1) 2
  have hh := matrix_operator_norm_square_le_frobenius A
  simp only [matrixFrobeniusSq,Fin.sum_univ_two] at hh
  nlinarith [norm_nonneg A]

def ellipticCovarianceMap (τ : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A 1 1,τ*A 1 0;conj τ*A 0 1,A 0 0]

theorem ellipticCovarianceMap_norm_le {τ : ℂ} (hτ : ‖τ‖ ≤ 1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖ellipticCovarianceMap τ A‖ ≤ 2*‖A‖ := by
  apply finTwoMatrix_norm_le_of_entries _ (norm_nonneg _)
  intro a b
  fin_cases a <;> fin_cases b
  · change ‖A 1 1‖ ≤ ‖A‖
    exact matrix_entry_norm_le_operator A 1 1
  · change ‖τ*A 1 0‖ ≤ ‖A‖
    rw [norm_mul]
    exact (mul_le_mul hτ (matrix_entry_norm_le_operator A 1 0) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · change ‖conj τ*A 0 1‖ ≤ ‖A‖
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul hτ (matrix_entry_norm_le_operator A 0 1) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · change ‖A 0 0‖ ≤ ‖A‖
    exact matrix_entry_norm_le_operator A 0 0

def ellipticCovarianceLinear (τ : ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := ellipticCovarianceMap τ
  map_add' A B := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ellipticCovarianceMap,mul_add]
  map_smul' c A := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ellipticCovarianceMap,smul_eq_mul,mul_left_comm]

def spectralShiftBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0,z;conj z,0]

theorem spectralShiftBlock_isHermitian (z : ℂ) : (spectralShiftBlock z).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spectralShiftBlock,Matrix.conjTranspose_apply]

theorem vertexBlock_mean_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) :
    ‖vertexBlock (meanReciprocalResolvent P D S z ξ) i i‖ ≤ 2/ξ.im := by
  have hh := finTwoMatrix_norm_le_of_entries (vertexBlock (meanReciprocalResolvent P D S z ξ) i i)
    (show 0 ≤ 1/ξ.im by positivity) (fun a b =>
      meanReciprocalResolvent_entry_norm_le P D S z hξ (vertexIndex i a) (vertexIndex i b))
  exact hh.trans_eq (by ring)

theorem vertexBlock_covariance_upper (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (b : Fin 2) :
    (ellipticCovarianceMap P.tau (vertexBlock R j j)*vertexBlock R i i) 0 b =
      upperPairResolventMain P R i j (vertexIndex i b) := by
  fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two,ellipticCovarianceMap,
    vertexBlock,vertexIndex,upperPairResolventMain] <;> ring <;> simp

theorem vertexBlock_covariance_lower (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (b : Fin 2) :
    (ellipticCovarianceMap P.tau (vertexBlock R j j)*vertexBlock R i i) 1 b =
      lowerPairResolventMain P R i j (vertexIndex i b) := by
  fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two,ellipticCovarianceMap,
    vertexBlock,vertexIndex,lowerPairResolventMain] <;> ring <;> simp

theorem vertexBlock_spectral_upper (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (z ξ : ℂ) (i : ι) (b : Fin 2) :
    ((spectralShiftBlock z-ξ • 1)*vertexBlock R i i) 0 b =
      z*R (Sum.inr i) (vertexIndex i b)-ξ*R (Sum.inl i) (vertexIndex i b) := by
  fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two,spectralShiftBlock,
    vertexBlock,vertexIndex,Matrix.one_apply] <;> ring

theorem vertexBlock_spectral_lower (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (z ξ : ℂ) (i : ι) (b : Fin 2) :
    ((spectralShiftBlock z-ξ • 1)*vertexBlock R i i) 1 b =
      (conj z)*R (Sum.inl i) (vertexIndex i b)-ξ*R (Sum.inr i) (vertexIndex i b) := by
  fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two,spectralShiftBlock,
    vertexBlock,vertexIndex,Matrix.one_apply] <;> ring

end EllipticLaw
