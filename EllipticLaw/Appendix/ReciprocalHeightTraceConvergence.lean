module

public import EllipticLaw.Appendix.ReciprocalAnalyticLimit
public import EllipticLaw.Appendix.NormalizedHeightStructure
public import EllipticLaw.Appendix.DysonMatrixUniqueness

/-! # The expected Hermitized height-trace limit for bounded log-Sobolev laws -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter Set Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.bounded_labels_of_bounded_coordinates (P : PairLaw)
    {B : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) ∧ (∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M) := by
  obtain ⟨MU,hMU,hU⟩ := continuous_ae_abs_bounded_of_ae_norm_le P.law hP
    P.U.toContinuousLinearMap.continuous.norm
  obtain ⟨MV,hMV,hV⟩ := continuous_ae_abs_bounded_of_ae_norm_le P.law hP
    P.V.toContinuousLinearMap.continuous.norm
  refine ⟨MU+MV,add_nonneg hMU hMV,?_,?_⟩
  · filter_upwards [hU] with x hx
    rw [abs_of_nonneg (norm_nonneg _)] at hx
    exact hx.trans (le_add_of_nonneg_right hMV)
  · filter_upwards [hV] with x hx
    rw [abs_of_nonneg (norm_nonneg _)] at hx
    exact hx.trans (le_add_of_nonneg_left hMU)

theorem expectedRegularizedHeightTrace_tendsto_bounded (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedHeightTrace (sampleMeasure P D (n+1))
      (fun w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η) atTop
        (nhds (ellipticDysonV P.rho z η)) := by
  obtain ⟨M,hM,hu,hv⟩ := P.bounded_labels_of_bounded_coordinates hP
  obtain ⟨F,hFa,hFl,hFmde⟩ := reciprocal_analytic_limit_dyson P D hτ hP hD hLP hLD S z hM hu hv
  let ξ : ℂ := (η:ℂ)*Complex.I
  have hξ : ξ ∈ positiveImaginaryDomain := by simpa only [ξ,positiveImaginaryDomain,mem_setOf_eq,
    Complex.mul_I_im,Complex.ofReal_re] using hη
  have hpt : Tendsto (fun n => normalizedMeanReciprocalBlock P D (S.S n) z ξ) atTop (nhds (F ξ)) :=
    hFl.tendsto_at hξ
  have hset : F ξ ∈ nonnegativeHeightBlockSet :=
    nonnegativeHeightBlockSet_isClosed.mem_of_tendsto hpt (Eventually.of_forall (fun n =>
      normalizedMeanReciprocalBlock_mem_heightSet P D (Nat.succ_pos n) (S.S n) z hη))
  have href := matrix_eq_referenceBlock_of_heightSet (F ξ) hset
  have hroot := hFmde ξ hξ
  rw [hτ] at hroot
  have hrootRef : dysonReferenceBlock (F ξ 0 0).im (-F ξ 0 1)*
      (spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
        ellipticCovarianceMap (P.rho:ℂ) (dysonReferenceBlock (F ξ 0 0).im (-F ξ 0 1)))=1 := by
    rw [← href]
    exact hroot
  have hvalues := dyson_matrix_root_values (norm_nonneg P.tau) P.tau_lt_one hη hset.2.2.2 hrootRef
  have hlim := (Complex.continuous_im.comp (matrixEntryCLM 0 0).continuous).tendsto (F ξ) |>.comp hpt
  have he (n : ℕ) : (normalizedMeanReciprocalBlock P D (S.S n) z ξ 0 0).im =
      expectedRegularizedHeightTrace (sampleMeasure P D (n+1))
        (fun w => Matrix.scalar (Fin (n+1)) z-reciprocalMatrix P D (S.S n) w) η := by
    rw [normalizedMeanReciprocalBlock_height_diagonal P D (Nat.succ_pos n) (S.S n) z hη 0]
    simp only [Complex.mul_I_im,Complex.ofReal_re]
  change Tendsto (fun n => (normalizedMeanReciprocalBlock P D (S.S n) z ξ 0 0).im)
    atTop (nhds ((F ξ 0 0).im)) at hlim
  simp_rw [he] at hlim
  rw [hvalues.1] at hlim
  exact hlim

end EllipticLaw
