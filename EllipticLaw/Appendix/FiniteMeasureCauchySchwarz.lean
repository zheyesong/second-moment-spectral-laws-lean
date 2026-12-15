module

public import EllipticLaw.Moments

/-! # Cauchy--Schwarz for the integral over a finite measure space -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integral_square_le_mass_mul_square_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  by_cases hzero : μ = 0
  · simp [hzero]
  let : NeZero μ := ⟨hzero⟩
  let ν := (μ Set.univ)⁻¹ • μ
  have hn : μ Set.univ ≠ 0 := NeZero.ne _
  have hm : 0 < μ.real Set.univ := ENNReal.toReal_pos hn (measure_ne_top μ Set.univ)
  have hc := ENNReal.inv_ne_top.mpr hn
  have h1 : Integrable f ν := hf.smul_measure hc
  have h2 : Integrable (fun x => f x ^ 2) ν := hf2.smul_measure hc
  have hh := integral_sq_le_integral_square h1 h2
  dsimp only [ν] at hh
  simp only [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hh
  change ((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ) ^ 2 ≤
    (μ.real Set.univ)⁻¹ * ∫ x, f x ^ 2 ∂μ at hh
  calc
    _ = (μ.real Set.univ) ^ 2 * (((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ) ^ 2) := by
      field_simp
    _ ≤ (μ.real Set.univ) ^ 2 * ((μ.real Set.univ)⁻¹ * ∫ x, f x ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by field_simp

end EllipticLaw
