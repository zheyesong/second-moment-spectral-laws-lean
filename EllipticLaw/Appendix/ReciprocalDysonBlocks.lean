module

public import EllipticLaw.Appendix.ReciprocalDysonRows
public import EllipticLaw.Appendix.MatrixDysonBlocks
public import EllipticLaw.Appendix.ProfileAlgebraContraction

/-! # Finite two-by-two Dyson residuals under the actual bounded sampling law -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def profileDysonResidual (P : PairLaw) {n : ℕ} (S : Profile (Fin n)) (z ξ : ℂ)
    (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((spectralShiftBlock z-ξ • 1)-
    (∑ j, (S i j:ℂ) • ellipticCovarianceMap P.tau (vertexBlock G j j)))*vertexBlock G i i-1

theorem profileDysonResidual_upper (P : PairLaw) {n : ℕ} (S : Profile (Fin n)) (z ξ : ℂ)
    (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i : Fin n) (b : Fin 2) :
    profileDysonResidual P S z ξ G i 0 b =
      z*G (Sum.inr i) (vertexIndex i b)-ξ*G (Sum.inl i) (vertexIndex i b)-
      (∑ j, (S i j:ℂ)*upperPairResolventMain P G i j (vertexIndex i b))-
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inl i) (vertexIndex i b) := by
  unfold profileDysonResidual
  rw [Matrix.sub_mul]
  simp only [Matrix.sub_apply,Finset.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    vertexBlock_spectral_upper,vertexBlock_covariance_upper]
  congr 1
  all_goals fin_cases b <;> simp [Matrix.one_apply,vertexIndex]

theorem profileDysonResidual_lower (P : PairLaw) {n : ℕ} (S : Profile (Fin n)) (z ξ : ℂ)
    (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i : Fin n) (b : Fin 2) :
    profileDysonResidual P S z ξ G i 1 b =
      (conj z)*G (Sum.inl i) (vertexIndex i b)-ξ*G (Sum.inr i) (vertexIndex i b)-
      (∑ j, (S i j:ℂ)*lowerPairResolventMain P G i j (vertexIndex i b))-
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inr i) (vertexIndex i b) := by
  unfold profileDysonResidual
  rw [Matrix.sub_mul]
  simp only [Matrix.sub_apply,Finset.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
    vertexBlock_spectral_lower,vertexBlock_covariance_lower]
  congr 1
  all_goals fin_cases b <;> simp [Matrix.one_apply,vertexIndex]

theorem reciprocal_profileDysonResidual_norm_le (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) :
    ‖profileDysonResidual P S z ξ (meanReciprocalResolvent P D S z ξ) i‖ ≤
      2*reciprocalDysonError P D CP CD M ε ξ := by
  apply finTwoMatrix_norm_le_of_entries _ (reciprocalDysonError_nonneg P D CP CD hM hε hξ)
  intro a b
  fin_cases a
  · change ‖profileDysonResidual P S z ξ (meanReciprocalResolvent P D S z ξ) i 0 b‖ ≤ _
    rw [profileDysonResidual_upper]
    exact reciprocal_upper_dyson_row P D hP hD hLP hLD S hS hε hb z hM hu hv hξ i (vertexIndex i b)
  · change ‖profileDysonResidual P S z ξ (meanReciprocalResolvent P D S z ξ) i 1 b‖ ≤ _
    rw [profileDysonResidual_lower]
    exact reciprocal_lower_dyson_row P D hP hD hLP hLD S hS hε hb z hM hu hv hξ i (vertexIndex i b)

end EllipticLaw
