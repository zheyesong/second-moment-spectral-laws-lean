module

public import EllipticLaw.Section4.RowPowerConcentration
public import EllipticLaw.Appendix.SmallBallScaleTransfer

/-! # Power concentration on the exact second-moment scale of an affine row -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def rowAffineForm {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) (x : ι → ℂ) : ℂ := a + rowLinearForm b x
def rowAffineScale {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ∑ j, ‖b j‖ ^ 2)

theorem rowAffineForm_measurable {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) : Measurable (rowAffineForm b a) :=
  measurable_const.add (rowLinearForm_measurable b)

theorem rowAffineForm_memLp (L : CenteredUnitLaw) {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) :
    MemLp (rowAffineForm b a) 2 (rowMeasure L ι) := (memLp_const a).add (rowLinearForm_memLp L b)

theorem rowAffineForm_mean (L : CenteredUnitLaw) {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) :
    (∫ x, rowAffineForm b a x ∂rowMeasure L ι) = a := by
  classical
  unfold rowAffineForm
  rw [integral_add (integrable_const a) ((rowLinearForm_memLp L b).integrable (by norm_num)), rowLinearForm_mean]
  simp

theorem rowAffineForm_secondMoment (L : CenteredUnitLaw) {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) :
    (∫ x, ‖rowAffineForm b a x‖ ^ 2 ∂rowMeasure L ι) = ‖a‖ ^ 2 + ∑ j, ‖b j‖ ^ 2 := by
  have hh := complex_variance_identity (rowAffineForm_memLp L b a)
  rw [rowAffineForm_mean] at hh
  change (∫ x, ‖rowAffineForm b a x - a‖ ^ 2 ∂rowMeasure L ι) =
    (∫ x, ‖rowAffineForm b a x‖ ^ 2 ∂rowMeasure L ι) - ‖a‖ ^ 2 at hh
  have he : (∫ x, ‖rowAffineForm b a x - a‖ ^ 2 ∂rowMeasure L ι) = ∑ j, ‖b j‖ ^ 2 := by
    simp only [rowAffineForm, add_sub_cancel_left, rowLinearForm_secondMoment]
  rw [he] at hh
  linarith

theorem rowAffineScale_nonneg {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) : 0 ≤ rowAffineScale b a := Real.sqrt_nonneg _

theorem rowAffineScale_square {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) :
    rowAffineScale b a ^ 2 = ‖a‖ ^ 2 + ∑ j, ‖b j‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem rowAffineScale_zero_coefficients {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ)
    (hzero : rowAffineScale b a = 0) : a = 0 ∧ ∀ j, b j = 0 := by
  have hh := rowAffineScale_square b a
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hh
  have hsum : 0 ≤ ∑ j, ‖b j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  refine ⟨ha, fun j => ?_⟩
  have hj : ‖b j‖ ^ 2 ≤ ∑ k, ‖b k‖ ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg ‖b k‖) (Finset.mem_univ j)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b j), sq_nonneg ‖a‖])

theorem row_affine_fullScale_powerSmallBall (L : CenteredUnitLaw) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ w : ℂ, HasPowerSmallBall L.law (fun z => z - w) B β) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧ ∀ {ι : Type} [Fintype ι] (b : ι → ℂ) (a : ℂ),
      0 < rowAffineScale b a → HasPowerSmallBall (rowMeasure L ι)
        (fun x => rowAffineForm b a x / (rowAffineScale b a : ℂ)) C α := by
  obtain ⟨A, α, hA, hα, hα1, hrow⟩ := row_linear_powerSmallBall L hB hβ hEntry
  refine ⟨A + 8, α / 2, by positivity, by positivity, by linarith, ?_⟩
  intro ι _ b a hM
  let σ := Real.sqrt (∑ j, ‖b j‖ ^ 2)
  have hE : 0 ≤ ∑ j, ‖b j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = ∑ j, ‖b j‖ ^ 2 := Real.sq_sqrt hE
  have hscale : rowAffineScale b a ^ 2 = ‖a‖ ^ 2 + σ ^ 2 := by rw [rowAffineScale_square, hσ2]
  have hi : Integrable (fun x => ‖rowAffineForm b a x - a‖ ^ 2) (rowMeasure L ι) := by
    simpa only [rowAffineForm, add_sub_cancel_left] using! memLp_norm_square_integrable (rowLinearForm_memLp L b)
  have hv : (∫ x, ‖rowAffineForm b a x - a‖ ^ 2 ∂rowMeasure L ι) ≤ 1 * σ ^ 2 := by
    simpa only [rowAffineForm, add_sub_cancel_left, one_mul, rowLinearForm_secondMoment] using! hσ2.symm.le
  have hSB : 0 < σ → ∀ w : ℂ, HasPowerSmallBall (rowMeasure L ι)
      (fun x => (rowAffineForm b a x - w) / (σ : ℂ)) A α := by
    intro hσp w
    have hnorm := normalized_row_coefficients_energy b hσp hσ2.symm
    have hh := hrow (fun j => b j / (σ : ℂ)) hnorm ((w - a) / (σ : ℂ))
    have he : (fun x => rowLinearForm (fun j => b j / (σ : ℂ)) x - (w - a) / (σ : ℂ)) =
        fun x => (rowAffineForm b a x - w) / (σ : ℂ) := by
      funext x
      rw [rowLinearForm_div_const]
      unfold rowAffineForm
      ring
    rwa [he] at hh
  have hh := smallBall_nonconstant_to_full_scale (rowMeasure L ι) (rowAffineForm b a) a
    hσ hM hA.le (by norm_num : (0 : ℝ) ≤ 1) hα (by linarith : α ≤ 2) hscale hi hv hSB
  convert hh using 1 <;> ring

end EllipticLaw.Section4
