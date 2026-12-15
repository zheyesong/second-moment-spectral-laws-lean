module

public import EllipticLaw.Appendix.ResolventCovariance

/-! # Holomorphy and bounds for the expected Hermitian resolvent -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype ι] [DecidableEq ι]

def expectedHermitianResolvent (μ : Measure Ω) (H : Ω → Matrix ι ι ℂ) (ξ : ℂ) : Matrix ι ι ℂ :=
  ∫ w, hermitianResolvent (H w) ξ ∂μ

theorem integrable_hermitianResolvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hHc : Continuous H) (hH : ∀ w, (H w).IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) : Integrable (fun w => hermitianResolvent (H w) ξ) μ := by
  apply (integrable_const (1/ξ.im : ℝ)).mono'
    (continuous_hermitianResolvent_of_continuous H hHc hH hξ.ne').aestronglyMeasurable
  exact ae_of_all μ (fun w => hermitianResolvent_norm_le (H w) (hH w) hξ)

theorem expectedHermitianResolvent_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ w, (H w).IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) : ‖expectedHermitianResolvent μ H ξ‖ ≤ 1/ξ.im := by
  simpa using! norm_integral_le_of_norm_le_const
    (ae_of_all μ (fun w => hermitianResolvent_norm_le (H w) (hH w) hξ))

theorem expectedHermitianResolvent_apply (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hHc : Continuous H) (hH : ∀ w, (H w).IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : ι) :
    expectedHermitianResolvent μ H ξ i j = ∫ w, hermitianResolvent (H w) ξ i j ∂μ := by
  exact ((matrixEntryCLM i j).integral_comp_comm (integrable_hermitianResolvent μ H hHc hH hξ)).symm

theorem expectedHermitianResolvent_entry_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ w, (H w).IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i j : ι) :
    ‖expectedHermitianResolvent μ H ξ i j‖ ≤ 1/ξ.im :=
  (matrix_entry_norm_le_operator _ i j).trans (expectedHermitianResolvent_norm_le μ H hH hξ)

theorem hermitianResolvent_nearby_norm_bound (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    {ξ ζ : ℂ} (hξ : 0 < ξ.im) (hζ : ξ.im/2 < ζ.im) :
    ‖hermitianResolvent H ζ‖ ≤ 2/ξ.im := by
  have hζ0 : 0 < ζ.im := (half_pos hξ).trans hζ
  have hh := (hermitianResolvent_norm_le H hH hζ0).trans
    (one_div_le_one_div_of_le (half_pos hξ) hζ.le)
  exact hh.trans_eq (by ring)

theorem hasDerivAt_expectedHermitianResolvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hHc : Continuous H) (hH : ∀ w, (H w).IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) :
    HasDerivAt (expectedHermitianResolvent μ H)
      (∫ w, hermitianResolvent (H w) ξ^2 ∂μ) ξ := by
  have hn : {ζ : ℂ | ξ.im/2 < ζ.im} ∈ 𝓝 ξ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show ξ.im/2 < ξ.im by linarith)
  have hc := continuous_hermitianResolvent_of_continuous H hHc hH hξ.ne'
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (s := {ζ : ℂ | ξ.im/2 < ζ.im})
    (F := fun ζ w => hermitianResolvent (H w) ζ)
    (F' := fun ζ w => hermitianResolvent (H w) ζ^2)
    (bound := fun _ => (2/ξ.im)^2) hn _ (integrable_hermitianResolvent μ H hHc hH hξ)
    (hc.pow 2).aestronglyMeasurable _ (integrable_const _) _).2
  · filter_upwards [hn] with ζ hζ
    exact (continuous_hermitianResolvent_of_continuous H hHc hH
      ((half_pos hξ).trans hζ).ne').aestronglyMeasurable
  · apply ae_of_all
    intro w ζ hζ
    exact (norm_pow_le' _ (by norm_num : 0 < (2:ℕ))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hermitianResolvent_nearby_norm_bound (H w) (hH w) hξ hζ) 2)
  · exact ae_of_all μ (fun w ζ hζ => hasDerivAt_hermitianResolvent (H w) (hH w)
      ((half_pos hξ).trans hζ).ne')

theorem expectedHermitianResolvent_lipschitz_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Matrix ι ι ℂ) (hHc : Continuous H) (hH : ∀ w, (H w).IsHermitian)
    {ξ ζ : ℂ} (hξ : 0 < ξ.im) (hζ : 0 < ζ.im) :
    ‖expectedHermitianResolvent μ H ξ-expectedHermitianResolvent μ H ζ‖ ≤
      ‖ξ-ζ‖/(ξ.im*ζ.im) := by
  unfold expectedHermitianResolvent
  rw [← integral_sub (integrable_hermitianResolvent μ H hHc hH hξ)
    (integrable_hermitianResolvent μ H hHc hH hζ)]
  simpa using! norm_integral_le_of_norm_le_const (ae_of_all μ (fun w =>
    hermitianResolvent_lipschitz_bound (H w) (hH w) hξ hζ))

end EllipticLaw
