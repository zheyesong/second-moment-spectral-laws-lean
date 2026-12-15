module

public import EllipticLaw.Appendix.PairMoments
public import EllipticLaw.Appendix.MixtureError

/-! # Complex second moments, with all cross-term integrability verified -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem mul_conj_real_norm_square (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

theorem complex_norm_add_square (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem complex_secondMoment_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) + (∫ x, ‖g x‖ ^ 2 ∂μ) +
      2 * (∫ x, f x * conj (g x) ∂μ).re := by
  have hfi := memLp_norm_square_integrable hf
  have hgi := memLp_norm_square_integrable hg
  have hcross := complex_gram_integrable hf hg
  have hc : Integrable (fun x => 2 * (f x * conj (g x)).re) μ := hcross.re.const_mul 2
  have hsum : Integrable (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) μ := hfi.add hgi
  simp_rw [complex_norm_add_square]
  have hre : (∫ x, (f x * conj (g x)).re ∂μ) = (∫ x, f x * conj (g x) ∂μ).re := by
    simpa using! integral_re hcross
  rw [integral_add hsum hc, integral_add hfi hgi, integral_const_mul, hre]

end EllipticLaw
