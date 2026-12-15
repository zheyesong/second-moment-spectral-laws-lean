module

public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.3: the actual L2 norm equals the second-moment integral -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem norm_toLp_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have hs : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = inner ℂ (hf.toLp f) (hf.toLp f) := by
    simpa only [Complex.ofReal_pow] using!
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Lp ℂ 2 μ) (hf.toLp f)).symm
  rw [hs, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K ]

end EllipticLaw
