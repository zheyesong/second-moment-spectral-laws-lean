module

public import EllipticLaw.Section4.IndependentComplexSecondMoment
public import EllipticLaw.Section4.RowMoments
public import EllipticLaw.Section4.DiniNonconcentration
public import EllipticLaw.Section4.GeneralAffineRowReplacement

/-! # Power concentration for every normalized independent row linear form -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem row_linear_powerSmallBall (L : CenteredUnitLaw) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ w : ℂ, HasPowerSmallBall L.law (fun z => z - w) B β) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ {ι : Type} [Fintype ι] (b : ι → ℂ), (∑ j, ‖b j‖ ^ 2 = 1) → ∀ w : ℂ,
        HasPowerSmallBall (rowMeasure L ι) (fun x => rowLinearForm b x - w) A α := by
  have hD := hasDiniSmallBall_of_power L.law hB hβ hEntry
  obtain ⟨r₀, hr₀, _, hQ⟩ := exists_dini_nonconcentration_scale L.law hD
  let α := min β 1 / 2
  let A := B + linearDiniConstant r₀ + 1
  have hC := linearDiniConstant_nonneg r₀
  have hα : 0 < α := div_pos (lt_min hβ zero_lt_one) (by norm_num)
  have hαhalf : α ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right β 1) (by norm_num)
  have hαβ : α ≤ β / 2 := div_le_div_of_nonneg_right (min_le_left β 1) (by norm_num)
  refine ⟨A, α, by dsimp [A]; linarith, hα, by linarith, ?_⟩
  intro ι _ b hb w r hr hr1
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsr1 : Real.sqrt r < 1 := by nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
  have hbase := rowLinear_probability_bound L hr₀ hQ b hb hr hr1.le w
  have hentry := concentrationFunction_le_of_power L.law hB hEntry hsr hsr1
  have hpow : (Real.sqrt r) ^ β ≤ r ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1.le
    linarith
  have hsqrt : Real.sqrt r ≤ r ^ α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le hαhalf
  have hE : (rowMeasure L ι).real {x | ‖rowLinearForm b x - w‖ ≤ r} ≤ A * r ^ α := by
    have h₁ := mul_le_mul_of_nonneg_left hpow hB
    have h₂ := mul_le_mul_of_nonneg_left hsqrt hC
    have hnonneg : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
    dsimp only [A]
    nlinarith
  calc
    _ = ENNReal.ofReal ((rowMeasure L ι).real {x | ‖rowLinearForm b x - w‖ ≤ r}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hE

theorem rowLinearForm_mean (L : CenteredUnitLaw) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℂ) :
    (∫ x, rowLinearForm b x ∂rowMeasure L ι) = 0 := by
  unfold rowLinearForm
  rw [integral_finsetSum _ (fun j _ => ((rowCoordinate_memLp L j).const_mul (b j)).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul, rowCoordinate_mean, mul_zero]

theorem rowLinearForm_secondMoment (L : CenteredUnitLaw) {ι : Type*} [Fintype ι] (b : ι → ℂ) :
    (∫ x, ‖rowLinearForm b x‖ ^ 2 ∂rowMeasure L ι) = ∑ j, ‖b j‖ ^ 2 := by
  have hh := independent_copy_linear_secondMoment L.law L.memLp measurable_id L.centered b
  rw [L.variance, mul_one] at hh
  exact hh

end EllipticLaw.Section4
