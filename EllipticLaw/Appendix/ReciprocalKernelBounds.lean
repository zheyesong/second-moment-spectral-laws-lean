module

public import EllipticLaw.Appendix.ReciprocalMainKernel

/-! # Integrability and uniform bounds for the finite self-energy kernels -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem upperPairResolventMain_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => upperPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  have h1 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inr j) (Sum.inl j) (Sum.inr i) q P.tau
  have h2 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inr j) (Sum.inr j) (Sum.inl i) q 1
  simpa only [upperPairResolventMain,mul_one,Pi.add_apply] using! h1.add h2

theorem upperPairResolventExtra_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => upperPairResolventExtra P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  have h1 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inr j) (Sum.inl i) (Sum.inr j) q (P.orientedSelfCovariance i j)
  have h2 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inr j) (Sum.inr i) (Sum.inl j) q (P.orientedCrossCovariance i j)
  simpa only [upperPairResolventExtra,Pi.add_apply] using! h1.add h2

theorem upperPairResolventKernel_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => upperPairResolventKernel P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  simp_rw [upperPairResolventKernel_split]
  exact (upperPairResolventMain_integrable P D S z hξ i j q).add
    (upperPairResolventExtra_integrable P D S z hξ i j q)

theorem upperPairResolventMain_norm_le (P : PairLaw) {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : Fin n) (q : Fin n ⊕ Fin n) :
    ‖upperPairResolventMain P (hermitianResolvent H ξ) i j q‖ ≤ 2/ξ.im^2 := by
  have hL : 0 ≤ 1/ξ.im := by positivity
  have hentry := hermitianResolvent_entry_bound H hH hξ
  have h1 := complex_three_factor_norm_le hL
    (hentry (Sum.inr j) (Sum.inl j)) P.tau_lt_one.le (hentry (Sum.inr i) q)
  have h2 := complex_three_factor_norm_le hL
    (hentry (Sum.inr j) (Sum.inr j)) (show ‖(1:ℂ)‖ ≤ 1 by simp) (hentry (Sum.inl i) q)
  simp only [mul_one] at h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem lowerPairResolventMain_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => lowerPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  have h1 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inl j) (Sum.inr j) (Sum.inl i) q (conj P.tau)
  have h2 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inl j) (Sum.inl j) (Sum.inr i) q 1
  simpa only [lowerPairResolventMain,mul_one,Pi.add_apply] using! h1.add h2

theorem lowerPairResolventExtra_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => lowerPairResolventExtra P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  have h1 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inl j) (Sum.inl i) (Sum.inr j) q (P.orientedCrossCovariance i j)
  have h2 := reciprocalResolvent_entry_kernel_integrable P D S z hξ
    (Sum.inl j) (Sum.inr i) (Sum.inl j) q (P.orientedLowerSelfCovariance i j)
  simpa only [lowerPairResolventExtra,Pi.add_apply] using! h1.add h2

theorem lowerPairResolventKernel_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    Integrable (fun w => lowerPairResolventKernel P (reciprocalResolvent P D S z ξ w) i j q)
      (sampleMeasure P D n) := by
  simp_rw [lowerPairResolventKernel_split]
  exact (lowerPairResolventMain_integrable P D S z hξ i j q).add
    (lowerPairResolventExtra_integrable P D S z hξ i j q)

theorem lowerPairResolventMain_norm_le (P : PairLaw) {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : Fin n) (q : Fin n ⊕ Fin n) :
    ‖lowerPairResolventMain P (hermitianResolvent H ξ) i j q‖ ≤ 2/ξ.im^2 := by
  have hL : 0 ≤ 1/ξ.im := by positivity
  have hentry := hermitianResolvent_entry_bound H hH hξ
  have h1 := complex_three_factor_norm_le (b := conj P.tau) hL
    (hentry (Sum.inl j) (Sum.inr j)) (by simpa only [Complex.norm_conj] using! P.tau_lt_one.le) (hentry (Sum.inl i) q)
  have h2 := complex_three_factor_norm_le hL
    (hentry (Sum.inl j) (Sum.inl j)) (show ‖(1:ℂ)‖ ≤ 1 by simp) (hentry (Sum.inr i) q)
  simp only [mul_one] at h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end EllipticLaw
