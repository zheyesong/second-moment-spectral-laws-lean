module

public import EllipticLaw.Appendix.ReciprocalKernelBounds
public import EllipticLaw.Appendix.FiniteRowError

/-! # Expected pseudo-covariance and factorization errors, uniformly in each row -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_upperPairResolventExtra_profile_bound (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) (t : Finset (Fin n)) :
    ‖∑ j ∈ t, (S i j:ℂ)*(∫ w, upperPairResolventExtra P (reciprocalResolvent P D S z ξ w) i j q
      ∂sampleMeasure P D n)‖ ≤ 2*ε/ξ.im^2 := by
  have he := integral_finsetSum t (fun j _ =>
    (upperPairResolventExtra_integrable P D S z hξ i j q).const_mul (S i j:ℂ))
  simp_rw [integral_const_mul] at he
  rw [← he]
  have hh := norm_integral_le_of_norm_le_const (ae_of_all (sampleMeasure P D n) (fun w =>
    upperPairResolventExtra_profile_bound P
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) (hermitization_isHermitian _) hξ S hS hε hb i q t))
  simpa using! hh

theorem upperPairResolventMain_profile_covariance (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i : Fin n) (q : Fin n ⊕ Fin n) :
    ‖∑ j, (S i j:ℂ)*(upperPairResolventMain P (meanReciprocalResolvent P D S z ξ) i j q-
      ∫ w, upperPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n)‖ ≤
        2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
  apply stochastic_complex_profile_norm_bound hS _
    (mul_nonneg (by norm_num) (reciprocalResolventCovarianceError_nonneg P D CP CD ε hξ)) _ i
  intro j
  rw [norm_sub_rev]
  exact upperPairResolventMain_covariance P D hP hD hLP hLD S hS.nonneg hε hb z hξ i j q

theorem expected_lowerPairResolventExtra_profile_bound (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) (t : Finset (Fin n)) :
    ‖∑ j ∈ t, (S i j:ℂ)*(∫ w, lowerPairResolventExtra P (reciprocalResolvent P D S z ξ w) i j q
      ∂sampleMeasure P D n)‖ ≤ 2*ε/ξ.im^2 := by
  have he := integral_finsetSum t (fun j _ =>
    (lowerPairResolventExtra_integrable P D S z hξ i j q).const_mul (S i j:ℂ))
  simp_rw [integral_const_mul] at he
  rw [← he]
  have hh := norm_integral_le_of_norm_le_const (ae_of_all (sampleMeasure P D n) (fun w =>
    lowerPairResolventExtra_profile_bound P
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) (hermitization_isHermitian _) hξ S hS hε hb i q t))
  simpa using! hh

theorem lowerPairResolventMain_profile_covariance (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i : Fin n) (q : Fin n ⊕ Fin n) :
    ‖∑ j, (S i j:ℂ)*(lowerPairResolventMain P (meanReciprocalResolvent P D S z ξ) i j q-
      ∫ w, lowerPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n)‖ ≤
        2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
  apply stochastic_complex_profile_norm_bound hS _
    (mul_nonneg (by norm_num) (reciprocalResolventCovarianceError_nonneg P D CP CD ε hξ)) _ i
  intro j
  rw [norm_sub_rev]
  exact lowerPairResolventMain_covariance P D hP hD hLP hLD S hS.nonneg hε hb z hξ i j q

end EllipticLaw
