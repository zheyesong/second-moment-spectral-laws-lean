module

public import EllipticLaw.Appendix.LawMixtures

/-! # Appendix A.5: convergence of an observable through a vanishing mixture -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lawMixture_integral_tendsto (μ ν : ℕ → Measure Ω) (p : ℕ → ℝ≥0)
    (hp : ∀ᶠ m in atTop, p m ≤ 1) {f : Ω → ℝ}
    (hfμ : ∀ᶠ m in atTop, Integrable f (μ m)) (hfν : ∀ᶠ m in atTop, Integrable f (ν m))
    {A : ℝ} (hμ : Tendsto (fun m => ∫ x, f x ∂μ m) atTop (nhds A))
    (hp0 : Tendsto (fun m => (p m : ℝ)) atTop (nhds 0))
    (hν : Tendsto (fun m => (p m : ℝ) * ∫ x, f x ∂ν m) atTop (nhds 0)) :
    Tendsto (fun m => ∫ x, f x ∂lawMixture (μ m) (ν m) (p m)) atTop (nhds A) := by
  have h := (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hp0).mul hμ).add hν
  simp only [sub_zero, one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hfμ, hfν, hp] with m hm hn hpm
  simpa only [smul_eq_mul] using
    (integral_lawMixture_real_coefficients (μ m) (ν m) (p m) hpm hm hn).symm

end EllipticLaw
