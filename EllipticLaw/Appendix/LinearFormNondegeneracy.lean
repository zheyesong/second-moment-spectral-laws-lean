module

public import EllipticLaw.Appendix.CoordinateLinearForms
public import EllipticLaw.Appendix.FiniteCoefficientBounds
public import EllipticLaw.Appendix.L2NormIdentity

/-! # Appendix A.3: complex linear forms under bounded support densities -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem boundedDensity_complex_linear_kernel_null {d : ℕ} (μ : Measure (Coordinates d))
    (hμ : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (L : Coordinates d →ₗ[ℝ] ℂ) (hL : L ≠ 0) : μ {x | L x = 0} = 0 := by
  have hparts : (Complex.reCLM.toLinearMap.comp L) ≠ 0 ∨
      (Complex.imCLM.toLinearMap.comp L) ≠ 0 := by
    by_contra h
    push Not at h
    apply hL
    ext x
    apply Complex.ext
    · simpa [LinearMap.comp_apply] using!
        congrArg (fun T : Coordinates d →ₗ[ℝ] ℝ => T x) h.1
    · simpa [LinearMap.comp_apply] using!
        congrArg (fun T : Coordinates d →ₗ[ℝ] ℝ => T x) h.2
  rcases hparts with hre | him
  · apply measure_mono_null (t := (LinearMap.ker (Complex.reCLM.toLinearMap.comp L) : Set _)) ?_
      (boundedDensity_linear_kernel_null μ hμ _ hre)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp [LinearMap.mem_ker, hx]
  · apply measure_mono_null (t := (LinearMap.ker (Complex.imCLM.toLinearMap.comp L) : Set _)) ?_
      (boundedDensity_linear_kernel_null μ hμ _ him)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp [LinearMap.mem_ker, hx]

theorem boundedDensity_complex_linear_eq_zero_of_ae {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (hμ : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (L : Coordinates d →ₗ[ℝ] ℂ) (ha : (fun x => L x) =ᵐ[μ] 0) : L = 0 := by
  by_contra hL
  have hn : ∀ᵐ x ∂μ, L x ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using boundedDensity_complex_linear_kernel_null μ hμ L hL
  obtain ⟨x, hx, hxn⟩ := (ha.and hn).exists
  exact hxn hx

theorem DiagonalLaw.coordinateForm_memLp (D : DiagonalLaw) (a : Fin D.dim → ℂ) :
    MemLp (fun x : Coordinates D.dim => coordinateLinearForm a (fun i => x i)) 2 D.law :=
  D.memLp_coordinates.continuousLinearMap_comp (coordinateFormLinearMap a).toContinuousLinearMap

theorem DiagonalLaw.coordinateForm_eq_zero_of_ae (D : DiagonalLaw) (a : Fin D.dim → ℂ)
    (ha : (fun x : Coordinates D.dim => coordinateLinearForm a (fun i => x i)) =ᵐ[D.law] 0) : a = 0 := by
  apply (coordinateFormLinearMap_eq_zero_iff a).mp
  exact boundedDensity_complex_linear_eq_zero_of_ae D.law D.bounded_density (coordinateFormLinearMap a) ha

end EllipticLaw
