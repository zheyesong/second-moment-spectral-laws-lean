module

public import EllipticLaw.Section4.Rescaling

/-! # Exact phase-polynomial rescaling and invariance of the fourth-moment ratio -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaleMatrix (M : Matrix ι ι ℂ) (r c : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => (Real.exp (-(r i + c j) / 2) : ℂ) * M i j

theorem phaseSum_row_column_scale (w : Equiv.Perm ι → ℂ) (M : Matrix ι ι ℂ) (r c : ι → ℂ) :
    phaseSum w (fun i j => r i * c j * M i j) =
      ((∏ i, r i) * ∏ j, c j) * phaseSum w M := by
  have hp (σ : Equiv.Perm ι) : (∏ i, r i * c (σ i) * M i (σ i)) =
      ((∏ i, r i) * ∏ j, c j) * ∏ i, M i (σ i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp σ]
  unfold phaseSum
  simp_rw [hp]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem phaseSum_scaleMatrix (w : Equiv.Perm ι → ℂ) (M : Matrix ι ι ℂ) (r c : ι → ℝ) :
    phaseSum w (scaleMatrix M r c) =
      (Real.exp (-rescalingTotal r c / 2) : ℂ) * phaseSum w M := by
  have he : scaleMatrix M r c =
      (fun i j => (Real.exp (-r i / 2) : ℂ) * (Real.exp (-c j / 2) : ℂ) * M i j) := by
    ext i j
    dsimp only [scaleMatrix]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hr : (∏ i, (Real.exp (-r i / 2) : ℂ)) = (Real.exp (-(∑ i, r i) / 2) : ℂ) := by
    rw [← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    rw [← Real.exp_sum]
    apply congrArg Real.exp
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hc : (∏ j, (Real.exp (-c j / 2) : ℂ)) = (Real.exp (-(∑ j, c j) / 2) : ℂ) := by
    rw [← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    rw [← Real.exp_sum]
    apply congrArg Real.exp
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [he, phaseSum_row_column_scale, hr, hc, ← Complex.ofReal_mul, ← Real.exp_add]
  have hsum : -(∑ i, r i) / 2 + -(∑ j, c j) / 2 = -rescalingTotal r c / 2 := by
    unfold rescalingTotal
    ring
  rw [hsum]

theorem norm_phaseSum_scaleMatrix (w : Equiv.Perm ι → ℂ) (M : Matrix ι ι ℂ) (r c : ι → ℝ) :
    ‖phaseSum w (scaleMatrix M r c)‖ = Real.exp (-rescalingTotal r c / 2) * ‖phaseSum w M‖ := by
  rw [phaseSum_scaleMatrix, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem randomMatrix_rescaleProfile (S : Profile ι) (r c : ι → ℝ) (x : SampleSpace ι) :
    randomMatrix (rescaleProfile S r c) x = scaleMatrix (randomMatrix S x) r c := by
  ext i j
  simp only [randomMatrix, rescaleProfile, scaleMatrix]
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, Complex.ofReal_mul]
  ring

theorem integral_phaseSum_scaleMatrix_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → Matrix ι ι ℂ) (w : Equiv.Perm ι → ℂ)
    (r c : ι → ℝ) (p : ℕ) :
    (∫ x, ‖phaseSum w (scaleMatrix (M x) r c)‖ ^ p ∂μ) =
      Real.exp (-rescalingTotal r c / 2) ^ p * (∫ x, ‖phaseSum w (M x)‖ ^ p ∂μ) := by
  simp_rw [norm_phaseSum_scaleMatrix, mul_pow]
  exact integral_const_mul _ _

theorem momentRatio_constant_scale (n : ℕ) {c : ℝ} (hc : c ≠ 0) (m f : ℝ) :
    momentRatio n (c ^ 2 * m) (c ^ 4 * f) = momentRatio n m f := by
  unfold momentRatio
  congr 2
  by_cases hm : m = 0
  · simp [hm]
  · field_simp [hc, hm]
    <;> ring

theorem phase_momentRatio_rescaling_invariant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → Matrix ι ι ℂ) (w : Equiv.Perm ι → ℂ)
    (r c : ι → ℝ) (n : ℕ) :
    momentRatio n (∫ x, ‖phaseSum w (scaleMatrix (M x) r c)‖ ^ 2 ∂μ)
      (∫ x, ‖phaseSum w (scaleMatrix (M x) r c)‖ ^ 4 ∂μ) =
    momentRatio n (∫ x, ‖phaseSum w (M x)‖ ^ 2 ∂μ) (∫ x, ‖phaseSum w (M x)‖ ^ 4 ∂μ) := by
  rw [integral_phaseSum_scaleMatrix_power, integral_phaseSum_scaleMatrix_power]
  exact momentRatio_constant_scale n (Real.exp_ne_zero _) _ _

end EllipticLaw.Section4
