module

public import EllipticLaw.Section4.CoupledAffineRow
public import EllipticLaw.Appendix.LogTransportNormalization

/-! # Coefficient-scale cancellation in the general one-row replacement bound -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {L M : CenteredUnitLaw} {ι : Type*} [Fintype ι]

theorem normalized_row_coefficients_energy (b : ι → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hb : ∑ j, ‖b j‖ ^ 2 = σ ^ 2) : ∑ j, ‖b j / (σ : ℂ)‖ ^ 2 = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, div_pow, ← Finset.sum_div]
  rw [hb, div_self (sq_pos_of_pos hσ).ne']

theorem rowLinearForm_div_const (b : ι → ℂ) (σ : ℂ) (x : ι → ℂ) :
    rowLinearForm (fun j => b j / σ) x = rowLinearForm b x / σ := by
  simp only [rowLinearForm, div_mul_eq_mul_div, ← Finset.sum_div]

theorem coupledAffineRowLeft_div_const (b : ι → ℂ) (a σ : ℂ) (x : ι → ℂ × ℂ) :
    coupledAffineRowLeft (fun j => b j / σ) (a / σ) x = coupledAffineRowLeft b a x / σ := by
  simp only [coupledAffineRowLeft, rowLinearForm_div_const, add_div]

theorem coupledAffineRowRight_div_const (b : ι → ℂ) (a σ : ℂ) (x : ι → ℂ × ℂ) :
    coupledAffineRowRight (fun j => b j / σ) (a / σ) x = coupledAffineRowRight b a x / σ := by
  simp only [coupledAffineRowRight, rowLinearForm_div_const, add_div]

theorem coupled_normalized_affine_rows_ae_nonzero (C : EntryCoupling L M)
    (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2) (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) (a : ℂ) :
    ∀ᵐ x ∂(coupledRowMeasure C ι), coupledAffineRowLeft b a x ≠ 0 ∧ coupledAffineRowRight b a x ≠ 0 := by
  have hD₁ := hasDiniSmallBall_map_add_const (rowLinearLaw L b) a
    (rowLinear_hasDiniSmallBall L hDL hr₀ hQL b hb)
  have hD₂ := hasDiniSmallBall_map_add_const (rowLinearLaw M b) a
    (rowLinear_hasDiniSmallBall M hDM hr₀ hQM b hb)
  rw [← coupledAffineRowLeft_law C b a] at hD₁
  rw [← coupledAffineRowRight_law C b a] at hD₂
  exact (dini_ae_ne_value _ (coupledAffineRowLeft_measurable b a) hD₁ 0).and
    (dini_ae_ne_value _ (coupledAffineRowRight_measurable b a) hD₂ 0)

theorem coupled_affine_row_log_transport_scaled (C : EntryCoupling L M)
    (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2) (b : ι → ℂ) (a : ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hb : ∑ j, ‖b j‖ ^ 2 = σ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|)
      (coupledRowMeasure C ι) ∧
      (∫ x, |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|
        ∂(coupledRowMeasure C ι)) ≤
        linearDiniEnvelope L.law (linearDiniConstant r₀) δ +
          linearDiniEnvelope M.law (linearDiniConstant r₀) δ + Real.sqrt C.meanSquare / δ := by
  have hbn := normalized_row_coefficients_energy b hσ hb
  have hh := coupled_normalized_affine_row_log_transport C hDL hDM hr₀ hQL hQM
    (fun j => b j / (σ : ℂ)) hbn (a / (σ : ℂ)) hδ hδ1
  have he : (fun x => |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|) =ᵐ[coupledRowMeasure C ι]
      (fun x => |Real.log ‖coupledAffineRowLeft (fun j => b j / (σ : ℂ)) (a / (σ : ℂ)) x‖ -
        Real.log ‖coupledAffineRowRight (fun j => b j / (σ : ℂ)) (a / (σ : ℂ)) x‖|) := by
    filter_upwards [coupled_normalized_affine_rows_ae_nonzero C hDL hDM hr₀ hQL hQM
      (fun j => b j / (σ : ℂ)) hbn (a / (σ : ℂ))] with x hx
    rw [coupledAffineRowLeft_div_const, coupledAffineRowRight_div_const] at hx ⊢
    have hleft : coupledAffineRowLeft b a x ≠ 0 := by
      intro hz
      exact hx.1 (by rw [hz, zero_div])
    have hright : coupledAffineRowRight b a x ≠ 0 := by
      intro hz
      exact hx.2 (by rw [hz, zero_div])
    rw [log_norm_difference_div_real_const hσ hleft hright]
  exact ⟨hh.1.congr he.symm, (integral_congr_ae he).trans_le hh.2⟩

theorem coupled_affine_row_log_transport (C : EntryCoupling L M)
    (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2) (b : ι → ℂ) (a : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|)
      (coupledRowMeasure C ι) ∧
      (∫ x, |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|
        ∂(coupledRowMeasure C ι)) ≤
        linearDiniEnvelope L.law (linearDiniConstant r₀) δ +
          linearDiniEnvelope M.law (linearDiniConstant r₀) δ + Real.sqrt C.meanSquare / δ := by
  let E := ∑ j, ‖b j‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hpos : 0 < E
  · exact coupled_affine_row_log_transport_scaled C hDL hDM hr₀ hQL hQM b a
      (Real.sqrt_pos.mpr hpos) (Real.sq_sqrt hE).symm hδ hδ1
  · have hzero : E = 0 := le_antisymm (le_of_not_gt hpos) hE
    have hb (j : ι) : b j = 0 := by
      have hh : ‖b j‖ ^ 2 ≤ E := Finset.single_le_sum (fun j _ => sq_nonneg ‖b j‖) (Finset.mem_univ j)
      rw [hzero] at hh
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b j)])
    have he : (fun x : ι → ℂ × ℂ => |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|) = fun _ => 0 := by
      funext x
      simp only [coupledAffineRowLeft, coupledAffineRowRight, rowLinearForm, hb, zero_mul,
        Finset.sum_const_zero, add_zero, sub_self, abs_zero]
    rw [he]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    have h₁ := linearDiniEnvelope_nonneg L.law (δ := δ) (linearDiniConstant_nonneg r₀)
    have h₂ := linearDiniEnvelope_nonneg M.law (δ := δ) (linearDiniConstant_nonneg r₀)
    positivity

end EllipticLaw.Section4
