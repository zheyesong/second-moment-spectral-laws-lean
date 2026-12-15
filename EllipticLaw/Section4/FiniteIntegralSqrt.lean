module

public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz

/-! # The finite-region square-root integral bound -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integrable_sqrt_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hi : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
      (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (μ.real Set.univ * ∫ x, f x ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (f x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hs : Integrable (fun x => Real.sqrt (f x)) μ := by
    apply ((integrable_const (1 : ℝ)).add hi).mono_nonneg hmeas
      (ae_of_all μ (fun x => Real.sqrt_nonneg _))
    filter_upwards [hpos] with x hx
    change Real.sqrt (f x) ≤ 1 + f x
    nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (f x) - 1)]
  have he : (fun x => Real.sqrt (f x) ^ 2) =ᵐ[μ] f :=
    hpos.mono (fun x hx => Real.sq_sqrt hx)
  have hiSq : Integrable (fun x => Real.sqrt (f x) ^ 2) μ := hi.congr he.symm
  have hh := integral_square_le_mass_mul_square_integral μ hs hiSq
  rw [integral_congr_ae he] at hh
  refine ⟨hs, ?_⟩
  exact (Real.le_sqrt (integral_nonneg (fun x => Real.sqrt_nonneg _))
    (mul_nonneg measureReal_nonneg (integral_nonneg_of_ae hpos))).mpr hh

end EllipticLaw.Section4
