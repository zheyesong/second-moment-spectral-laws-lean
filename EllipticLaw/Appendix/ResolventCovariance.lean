module

public import EllipticLaw.Appendix.ReciprocalResolventConcentration

/-! # Factorization of products of resolvent entries

Concentration controls covariance without any independence assumption on the
two entries. All constants are uniform in the matrix dimension.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem complex_covariance_norm_le_meanDeviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x => f x*g x) μ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    ‖(∫ x, f x*g x ∂μ)-(∫ x, f x ∂μ)*(∫ x, g x ∂μ)‖ ≤
      M*(∫ x, ‖f x-∫ y, f y ∂μ‖ ∂μ) := by
  have heq : (∫ x, (f x-∫ y, f y ∂μ)*g x ∂μ) =
      (∫ x, f x*g x ∂μ)-(∫ x, f x ∂μ)*(∫ x, g x ∂μ) := by
    simp_rw [sub_mul]
    rw [integral_sub hfg (hg.const_mul _),integral_const_mul]
  rw [← heq,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.sub (integrable_const _)).norm.const_mul M)
  filter_upwards [hbound] with x hx
  rw [norm_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem continuous_hermitianResolvent_of_continuous {Ω ι : Type*} [TopologicalSpace Ω]
    [Fintype ι] [DecidableEq ι] (H : Ω → Matrix ι ι ℂ) (hH : Continuous H)
    (hHerm : ∀ x, (H x).IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    Continuous (fun x => hermitianResolvent (H x) ξ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (contDiffAt_hermitianResolvent_matrix (H x) (hHerm x) hξ 1).continuousAt.comp_of_eq
    hH.continuousAt rfl

theorem continuous_reciprocal_hermitianResolvent (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    Continuous (fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ) := by
  apply continuous_hermitianResolvent_of_continuous
  · exact hermitizationLinear.toContinuousLinearMap.continuous.comp
      (continuous_const.sub (reciprocalMatrix_continuous P D S))
  · intro w
    exact hermitization_isHermitian _
  · exact hξ

theorem reciprocal_resolvent_entry_covariance (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε)
    (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (i j k l : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, R w i j*R w k l ∂sampleMeasure P D n)-
      (∫ w, R w i j ∂sampleMeasure P D n)*(∫ w, R w k l ∂sampleMeasure P D n)‖ ≤
      (2*resolventConcentrationConstant (max CP CD)*
        Real.sqrt ((4*supportForwardConstant P D)*ε/ξ.im^4))/ξ.im := by
  intro R
  have hcont := continuous_reciprocal_hermitianResolvent P D S z hξ.ne'
  have hf : Continuous (fun w => R w i j) :=
    (matrixEntryCLM i j).continuous.comp hcont
  have hg : Continuous (fun w => R w k l) :=
    (matrixEntryCLM k l).continuous.comp hcont
  have hfb : ∀ w, ‖R w i j‖ ≤ 1/ξ.im := fun w =>
    hermitianResolvent_entry_bound _ (hermitization_isHermitian _) hξ i j
  have hgb : ∀ w, ‖R w k l‖ ≤ 1/ξ.im := fun w =>
    hermitianResolvent_entry_bound _ (hermitization_isHermitian _) hξ k l
  have hfi : Integrable (fun w => R w i j) (sampleMeasure P D n) :=
    (integrable_const (1/ξ.im : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hfb)
  have hgi : Integrable (fun w => R w k l) (sampleMeasure P D n) :=
    (integrable_const (1/ξ.im : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hfg : Integrable (fun w => R w i j*R w k l) (sampleMeasure P D n) := by
    apply (integrable_const (1/ξ.im^2 : ℝ)).mono' (hf.mul hg).aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖R w i j*R w k l‖ ≤ 1/ξ.im^2
    rw [norm_mul]
    exact (mul_le_mul (hfb w) (hgb w) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hc := complex_covariance_norm_le_meanDeviation (sampleMeasure P D n) hfi hgi hfg
    (show 0 ≤ 1/ξ.im by positivity) (ae_of_all _ hgb)
  have hd := reciprocal_resolvent_entry_meanDeviation P D hP hD hLP hLD S hS hε hbound z hξ i j
  exact hc.trans ((mul_le_mul_of_nonneg_left hd (show 0 ≤ 1/ξ.im by positivity)).trans_eq (by ring))

end EllipticLaw
