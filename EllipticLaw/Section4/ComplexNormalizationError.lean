module

public import EllipticLaw.Section4.NormalizedComplexLaw
public import EllipticLaw.Appendix.CenteringBounds

/-! # Mean-square control survives exact variance normalization -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem complex_scaled_difference_square (z : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ‖z / (σ : ℂ) - z‖ ^ 2 = (σ⁻¹ - 1) ^ 2 * ‖z‖ ^ 2 := by
  have he : z / (σ : ℂ) - z = ((σ⁻¹ - 1 : ℝ) : ℂ) * z := by
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem meanSquare_normalization_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : Ω → ℂ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (a : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hvar : (∫ x, ‖G x - a‖ ^ 2 ∂μ) = σ ^ 2) :
    (∫ x, ‖F x - (G x - a) / (σ : ℂ)‖ ^ 2 ∂μ) ≤
      4 * (∫ x, ‖F x - G x‖ ^ 2 ∂μ) + 4 * ‖a‖ ^ 2 + 2 * (σ - 1) ^ 2 := by
  have hcenter : MemLp (fun x => G x - a) 2 μ := hG.sub (memLp_const a)
  have hdiff : MemLp (fun x => (G x - a) / (σ : ℂ) - (G x - a)) 2 μ :=
    (memLp_div_real_const hcenter σ).sub hcenter
  have hbase : MemLp (fun x => F x - (G x - a)) 2 μ := hF.sub hcenter
  have hh := mean_square_sub_bound μ hbase hdiff
  have he (x : Ω) : (F x - (G x - a)) - ((G x - a) / (σ : ℂ) - (G x - a)) =
      F x - (G x - a) / (σ : ℂ) := by ring
  simp_rw [he] at hh
  have hscale : (∫ x, ‖(G x - a) / (σ : ℂ) - (G x - a)‖ ^ 2 ∂μ) = (σ - 1) ^ 2 := by
    simp_rw [complex_scaled_difference_square _ hσ]
    rw [integral_const_mul, hvar]
    field_simp <;> ring
  rw [hscale] at hh
  have hc := mean_square_centering_comparison μ hF hG a
  linarith

end EllipticLaw.Section4
