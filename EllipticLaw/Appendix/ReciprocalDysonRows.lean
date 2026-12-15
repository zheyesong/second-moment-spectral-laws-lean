module

public import EllipticLaw.Appendix.ReciprocalOffDiagonalErrors
public import EllipticLaw.Appendix.ExpectedReciprocalKernelErrors
public import EllipticLaw.Appendix.ReciprocalDiagonalResolvent

/-! # Quantitative finite self-consistent equations for the actual bounded law -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def reciprocalDysonError (P : PairLaw) (D : DiagonalLaw) (CP CD M ε : ℝ) (ξ : ℂ) : ℝ :=
  (48*M^3/ξ.im^3)*Real.sqrt ε+Real.sqrt ε/ξ.im+4*ε/ξ.im^2+
    2*reciprocalResolventCovarianceError P D CP CD ε ξ

theorem reciprocalDysonError_nonneg (P : PairLaw) (D : DiagonalLaw)
    (CP CD : ℝ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) {ξ : ℂ} (hξ : 0 < ξ.im) :
    0 ≤ reciprocalDysonError P D CP CD M ε ξ := by
  unfold reciprocalDysonError
  have hc := reciprocalResolventCovarianceError_nonneg P D CP CD ε hξ
  positivity

theorem reciprocalDysonError_tendsto_zero (P : PairLaw) (D : DiagonalLaw)
    (CP CD M : ℝ) (ξ : ℂ) {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => reciprocalDysonError P D CP CD M (ε n) ξ) Filter.atTop (nhds 0) := by
  have hc : Continuous (fun t : ℝ => reciprocalDysonError P D CP CD M t ξ) := by
    unfold reciprocalDysonError reciprocalResolventCovarianceError
    fun_prop
  have hh := hc.continuousAt.tendsto.comp hε
  simpa only [reciprocalDysonError,reciprocalResolventCovarianceError,Real.sqrt_zero,
    mul_zero,zero_div,add_zero,zero_add] using! hh

theorem reciprocal_upper_dyson_row (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) :
    let G := meanReciprocalResolvent P D S z ξ
    ‖z*G (Sum.inr i) q-ξ*G (Sum.inl i) q-
      (∑ j, (S i j:ℂ)*upperPairResolventMain P G i j q)-
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inl i) q‖ ≤
      reciprocalDysonError P D CP CD M ε ξ := by
  intro G
  let μ := sampleMeasure P D n
  let R := reciprocalResolvent P D S z ξ
  let a := z*G (Sum.inr i) q-ξ*G (Sum.inl i) q
  let d := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inl i) q
  let f := fun j => ∫ w, (-reciprocalMatrix P D S w i j)*R w (Sum.inr j) q ∂μ
  let k := fun j => (S i j:ℂ)*(∫ w, upperPairResolventKernel P (R w) i j q ∂μ)
  let p := fun j => (S i j:ℂ)*(∫ w, upperPairResolventMain P (R w) i j q ∂μ)
  let e := fun j => (S i j:ℂ)*(∫ w, upperPairResolventExtra P (R w) i j q ∂μ)
  let m := fun j => (S i j:ℂ)*upperPairResolventMain P G i j q
  have hraw : a+(∑ j, f j)=d := meanReciprocalResolvent_upper_row P D S hS.nonneg z hξ i q
  have hk (j : Fin n) : k j=p j+e j := by
    have he : (∫ w, upperPairResolventKernel P (R w) i j q ∂μ) =
        (∫ w, upperPairResolventMain P (R w) i j q ∂μ)+
        (∫ w, upperPairResolventExtra P (R w) i j q ∂μ) := by
      simp_rw [upperPairResolventKernel_split]
      simpa only [Pi.add_apply] using! integral_add
        (upperPairResolventMain_integrable P D S z hξ i j q)
        (upperPairResolventExtra_integrable P D S z hξ i j q)
    dsimp only [k,p,e]
    rw [he,mul_add]
  have hA : ‖∑ j ∈ Finset.univ.erase i, (f j+k j)‖ ≤ (48*M^3/ξ.im^3)*Real.sqrt ε :=
    reciprocal_upper_offDiagonal_error P D S hS hε hb z hM hu hv hξ i q
  have hB : ‖f i‖ ≤ Real.sqrt ε/ξ.im := by
    exact (reciprocalMatrix_resolvent_meanProduct_norm_le P D S hS.nonneg z hξ i i (Sum.inr i) q).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hb i i)) hξ.le)
  have hC : ‖p i‖ ≤ 2*ε/ξ.im^2 := by
    have hm : ‖∫ w, upperPairResolventMain P (R w) i i q ∂μ‖ ≤ 2/ξ.im^2 := by
      have hh := norm_integral_le_of_norm_le_const (ae_of_all μ (fun w =>
        upperPairResolventMain_norm_le P
          (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w))
          (hermitization_isHermitian _) hξ i i q))
      simpa using! hh
    dsimp only [p]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hS.nonneg i i)]
    exact (mul_le_mul (hb i i) hm (norm_nonneg _) hε).trans_eq (by ring)
  have hDextra : ‖∑ j ∈ Finset.univ.erase i, e j‖ ≤ 2*ε/ξ.im^2 :=
    expected_upperPairResolventExtra_profile_bound P D S hS.nonneg hε hb z hξ i q (Finset.univ.erase i)
  have hE : ‖∑ j, (m j-p j)‖ ≤ 2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
    simpa only [m,p,mul_sub] using!
      upperPairResolventMain_profile_covariance P D hP hD hLP hLD S hS hε hb z hξ i q
  have hh := finite_row_error_bound i a d f k p e m hraw hk hA hB hC hDextra hE
  exact hh.trans_eq (by unfold reciprocalDysonError; ring)

theorem reciprocal_lower_dyson_row (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) :
    let G := meanReciprocalResolvent P D S z ξ
    ‖(conj z)*G (Sum.inl i) q-ξ*G (Sum.inr i) q-
      (∑ j, (S i j:ℂ)*lowerPairResolventMain P G i j q)-
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inr i) q‖ ≤
      reciprocalDysonError P D CP CD M ε ξ := by
  intro G
  let μ := sampleMeasure P D n
  let R := reciprocalResolvent P D S z ξ
  let a := (conj z)*G (Sum.inl i) q-ξ*G (Sum.inr i) q
  let d := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inr i) q
  let f := fun j => ∫ w, (-conj (reciprocalMatrix P D S w j i))*R w (Sum.inl j) q ∂μ
  let k := fun j => (S i j:ℂ)*(∫ w, lowerPairResolventKernel P (R w) i j q ∂μ)
  let p := fun j => (S i j:ℂ)*(∫ w, lowerPairResolventMain P (R w) i j q ∂μ)
  let e := fun j => (S i j:ℂ)*(∫ w, lowerPairResolventExtra P (R w) i j q ∂μ)
  let m := fun j => (S i j:ℂ)*lowerPairResolventMain P G i j q
  have hraw : a+(∑ j, f j)=d := meanReciprocalResolvent_lower_row P D S hS.nonneg z hξ i q
  have hk (j : Fin n) : k j=p j+e j := by
    have he : (∫ w, lowerPairResolventKernel P (R w) i j q ∂μ) =
        (∫ w, lowerPairResolventMain P (R w) i j q ∂μ)+
        (∫ w, lowerPairResolventExtra P (R w) i j q ∂μ) := by
      simp_rw [lowerPairResolventKernel_split]
      simpa only [Pi.add_apply] using! integral_add
        (lowerPairResolventMain_integrable P D S z hξ i j q)
        (lowerPairResolventExtra_integrable P D S z hξ i j q)
    dsimp only [k,p,e]
    rw [he,mul_add]
  have hA : ‖∑ j ∈ Finset.univ.erase i, (f j+k j)‖ ≤ (48*M^3/ξ.im^3)*Real.sqrt ε :=
    reciprocal_lower_offDiagonal_error P D S hS hε hb z hM hu hv hξ i q
  have hB : ‖f i‖ ≤ Real.sqrt ε/ξ.im := by
    exact (reciprocalMatrix_conj_resolvent_meanProduct_norm_le P D S hS.nonneg z hξ i i (Sum.inl i) q).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hb i i)) hξ.le)
  have hC : ‖p i‖ ≤ 2*ε/ξ.im^2 := by
    have hm : ‖∫ w, lowerPairResolventMain P (R w) i i q ∂μ‖ ≤ 2/ξ.im^2 := by
      have hh := norm_integral_le_of_norm_le_const (ae_of_all μ (fun w =>
        lowerPairResolventMain_norm_le P
          (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w))
          (hermitization_isHermitian _) hξ i i q))
      simpa using! hh
    dsimp only [p]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hS.nonneg i i)]
    exact (mul_le_mul (hb i i) hm (norm_nonneg _) hε).trans_eq (by ring)
  have hDextra : ‖∑ j ∈ Finset.univ.erase i, e j‖ ≤ 2*ε/ξ.im^2 :=
    expected_lowerPairResolventExtra_profile_bound P D S hS.nonneg hε hb z hξ i q (Finset.univ.erase i)
  have hE : ‖∑ j, (m j-p j)‖ ≤ 2*reciprocalResolventCovarianceError P D CP CD ε ξ := by
    simpa only [m,p,mul_sub] using!
      lowerPairResolventMain_profile_covariance P D hP hD hLP hLD S hS hε hb z hξ i q
  have hh := finite_row_error_bound i a d f k p e m hraw hk hA hB hC hDextra hE
  exact hh.trans_eq (by unfold reciprocalDysonError; ring)

end EllipticLaw
