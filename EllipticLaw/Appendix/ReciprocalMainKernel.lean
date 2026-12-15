module

public import EllipticLaw.Appendix.ReciprocalResolventMean
public import EllipticLaw.Appendix.PairResolventErrors

/-! # Main self-energy kernels and their expected factorization -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def upperPairResolventMain (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inr j) (Sum.inl j)*P.tau*R (Sum.inr i) q+
  R (Sum.inr j) (Sum.inr j)*R (Sum.inl i) q

def lowerPairResolventMain (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inl j) (Sum.inr j)*(conj P.tau)*R (Sum.inl i) q+
  R (Sum.inl j) (Sum.inl j)*R (Sum.inr i) q

theorem upperPairResolventKernel_split (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) :
    upperPairResolventKernel P R i j q =
      upperPairResolventMain P R i j q+upperPairResolventExtra P R i j q := by
  dsimp only [upperPairResolventKernel,upperPairResolventMain,upperPairResolventExtra]
  ring

theorem lowerPairResolventKernel_split (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) :
    lowerPairResolventKernel P R i j q =
      lowerPairResolventMain P R i j q+lowerPairResolventExtra P R i j q := by
  dsimp only [lowerPairResolventKernel,lowerPairResolventMain,lowerPairResolventExtra]
  ring

theorem complex_three_factor_norm_le {a b c : ℂ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ L) : ‖a*b*c‖ ≤ L^2 := by
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hL) hc
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem complex_two_kernel_covariance_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f1 g1 f2 g2 : Ω → ℂ) (c : ℂ) {D : ℝ} (hD : 0 ≤ D) (hc : ‖c‖ ≤ 1)
    (hi1 : Integrable (fun w => f1 w*g1 w) μ) (hi2 : Integrable (fun w => f2 w*g2 w) μ)
    (hb1 : ‖(∫ w, f1 w*g1 w ∂μ)-(∫ w, f1 w ∂μ)*(∫ w, g1 w ∂μ)‖ ≤ D)
    (hb2 : ‖(∫ w, f2 w*g2 w ∂μ)-(∫ w, f2 w ∂μ)*(∫ w, g2 w ∂μ)‖ ≤ D) :
    ‖(∫ w, f1 w*c*g1 w+f2 w*g2 w ∂μ)-
      ((∫ w, f1 w ∂μ)*c*(∫ w, g1 w ∂μ)+(∫ w, f2 w ∂μ)*(∫ w, g2 w ∂μ))‖ ≤ 2*D := by
  have he : (fun w => f1 w*c*g1 w+f2 w*g2 w) =
      (fun w => c*(f1 w*g1 w)+f2 w*g2 w) := by funext w; ring
  rw [he,integral_add (hi1.const_mul c) hi2,integral_const_mul]
  have halg : c*(∫ w, f1 w*g1 w ∂μ)+(∫ w, f2 w*g2 w ∂μ)-
      ((∫ w, f1 w ∂μ)*c*(∫ w, g1 w ∂μ)+(∫ w, f2 w ∂μ)*(∫ w, g2 w ∂μ)) =
      c*((∫ w, f1 w*g1 w ∂μ)-(∫ w, f1 w ∂μ)*(∫ w, g1 w ∂μ))+
      ((∫ w, f2 w*g2 w ∂μ)-(∫ w, f2 w ∂μ)*(∫ w, g2 w ∂μ)) := by ring
  rw [halg]
  calc
    _ ≤ ‖c*((∫ w, f1 w*g1 w ∂μ)-(∫ w, f1 w ∂μ)*(∫ w, g1 w ∂μ))‖+
        ‖(∫ w, f2 w*g2 w ∂μ)-(∫ w, f2 w ∂μ)*(∫ w, g2 w ∂μ)‖ := norm_add_le _ _
    _ ≤ 1*D+D := by rw [norm_mul]; gcongr
    _ = _ := by ring

def reciprocalResolventCovarianceError (P : PairLaw) (D : DiagonalLaw) (CP CD ε : ℝ) (ξ : ℂ) : ℝ :=
  (2*resolventConcentrationConstant (max CP CD)*
    Real.sqrt ((4*supportForwardConstant P D)*ε/ξ.im^4))/ξ.im

theorem reciprocalResolventCovarianceError_nonneg (P : PairLaw) (D : DiagonalLaw)
    (CP CD ε : ℝ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    0 ≤ reciprocalResolventCovarianceError P D CP CD ε ξ := by
  unfold reciprocalResolventCovarianceError resolventConcentrationConstant
  positivity

theorem upperPairResolventMain_covariance (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    ‖(∫ w, upperPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n)-
      upperPairResolventMain P (meanReciprocalResolvent P D S z ξ) i j q‖ ≤
        2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
  have hp (a b c d : Fin n ⊕ Fin n) : Integrable
      (fun w => reciprocalResolvent P D S z ξ w a b*reciprocalResolvent P D S z ξ w c d)
        (sampleMeasure P D n) := by
    simpa only [mul_one] using reciprocalResolvent_entry_kernel_integrable P D S z hξ a b c d 1
  have hc (a b c d : Fin n ⊕ Fin n) :=
    reciprocal_resolvent_entry_covariance P D hP hD hLP hLD S hS hε hb z hξ a b c d
  have hh := complex_two_kernel_covariance_norm_le (sampleMeasure P D n)
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inr j) (Sum.inl j))
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inr i) q)
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inr j) (Sum.inr j))
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inl i) q) P.tau
    (reciprocalResolventCovarianceError_nonneg P D CP CD ε hξ) P.tau_lt_one.le
    (hp _ _ _ _) (hp _ _ _ _) (hc _ _ _ _) (hc _ _ _ _)
  simpa only [upperPairResolventMain,meanReciprocalResolvent_apply P D S z hξ] using! hh

theorem lowerPairResolventMain_covariance (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (q : Fin n ⊕ Fin n) :
    ‖(∫ w, lowerPairResolventMain P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n)-
      lowerPairResolventMain P (meanReciprocalResolvent P D S z ξ) i j q‖ ≤
        2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
  have hp (a b c d : Fin n ⊕ Fin n) : Integrable
      (fun w => reciprocalResolvent P D S z ξ w a b*reciprocalResolvent P D S z ξ w c d)
        (sampleMeasure P D n) := by
    simpa only [mul_one] using reciprocalResolvent_entry_kernel_integrable P D S z hξ a b c d 1
  have hc (a b c d : Fin n ⊕ Fin n) :=
    reciprocal_resolvent_entry_covariance P D hP hD hLP hLD S hS hε hb z hξ a b c d
  have hh := complex_two_kernel_covariance_norm_le (sampleMeasure P D n)
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inl j) (Sum.inr j))
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inl i) q)
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inl j) (Sum.inl j))
    (fun w => reciprocalResolvent P D S z ξ w (Sum.inr i) q) (conj P.tau)
    (reciprocalResolventCovarianceError_nonneg P D CP CD ε hξ) (by simpa only [Complex.norm_conj] using! P.tau_lt_one.le)
    (hp _ _ _ _) (hp _ _ _ _) (hc _ _ _ _) (hc _ _ _ _)
  simpa only [lowerPairResolventMain,meanReciprocalResolvent_apply P D S z hξ] using! hh

end EllipticLaw
