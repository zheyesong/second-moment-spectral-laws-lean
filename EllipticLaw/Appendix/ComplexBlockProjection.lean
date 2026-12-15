module

public import EllipticLaw.Appendix.RealProjectionNormalization
public import EllipticLaw.Appendix.SmallBallDomination

/-! # Recovering complex concentration from real coordinate projections -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realBlockEnergy_div {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : (i : ι) → Fin (d i) → ℝ) (B : ℝ) :
    (∑ i, realRowEnergy (fun j => a i j/B)) = (∑ i, realRowEnergy (a i))/B^2 := by
  simp only [realRowEnergy,div_pow,← Finset.sum_div]

theorem realCoordinateProjection_div {d : ℕ} (a : Fin d → ℝ) (x : Coordinates d) (B : ℝ) :
    realCoordinateProjection (fun j => a j/B) x = realCoordinateProjection a x/B := by
  simp only [realCoordinateProjection,div_mul_eq_mul_div,← Finset.sum_div]

theorem complex_smallBall_from_real_block_projection {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ι → ℕ) (X : (i : ι) → Ω → Coordinates (d i)) {A α : ℝ} (hα : 0 ≤ α)
    (hReal : ∀ (a : (i : ι) → Fin (d i) → ℝ), (∑ i, realRowEnergy (a i)) = 1 →
      ∀ z : ℂ, HasPowerSmallBall μ
        (fun ω => ((∑ i, realCoordinateProjection (a i) (X i ω) : ℝ) : ℂ)-z) A α)
    (a : (i : ι) → Fin (d i) → ℝ) (hE : 1/4 ≤ ∑ i, realRowEnergy (a i))
    (F : Ω → ℂ) (r : ℝ)
    (hproj : ∀ ω, |(∑ i, realCoordinateProjection (a i) (X i ω))-r| ≤ ‖F ω‖) :
    HasPowerSmallBall μ F (max A 1 * 2^α) α := by
  let E := ∑ i, realRowEnergy (a i)
  have hEp : 0 < E := by dsimp [E]; linarith
  let B := Real.sqrt E
  have hB : 0 < B := Real.sqrt_pos.mpr hEp
  have hB2 : B^2 = E := Real.sq_sqrt hEp.le
  have hBhalf : 1/2 ≤ B := by dsimp only [E] at hB2; nlinarith
  have he : (∑ i, realRowEnergy (fun j => a i j/B)) = 1 := by
    rw [realBlockEnergy_div, hB2]
    exact div_self hEp.ne'
  have hh := (hReal (fun i j => a i j/B) he (r/B)).mono_constant (le_max_left A 1)
  apply hh.of_norm_domination (le_max_right A 1) hα (by norm_num : (0:ℝ) < 2)
  intro ω
  simp only [realCoordinateProjection_div,← Finset.sum_div,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hB]
  rw [← sub_div,abs_div,abs_of_pos hB]
  apply (div_le_iff₀ hB).mpr
  have hp := hproj ω
  have hn := norm_nonneg (F ω)
  nlinarith

theorem complex_block_part_energy {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : (i : ι) → Fin (d i) → ℂ) :
    (∑ i, realRowEnergy (fun j => (a i j).re)) +
      (∑ i, realRowEnergy (fun j => (a i j).im)) = ∑ i, coefficientEnergy (a i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [realRowEnergy,coefficientEnergy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem complex_block_real_part {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : (i : ι) → Fin (d i) → ℂ) (x : (i : ι) → Coordinates (d i)) :
    (∑ i, coordinateLinearForm (a i) (fun j => x i j)).re =
      ∑ i, realCoordinateProjection (fun j => (a i j).re) (x i) := by
  simp only [coordinateLinearForm,realCoordinateProjection,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem complex_block_imag_part {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (a : (i : ι) → Fin (d i) → ℂ) (x : (i : ι) → Coordinates (d i)) :
    (∑ i, coordinateLinearForm (a i) (fun j => x i j)).im =
      ∑ i, realCoordinateProjection (fun j => (a i j).im) (x i) := by
  simp only [coordinateLinearForm,realCoordinateProjection,Complex.im_sum,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]

theorem complex_block_smallBall_of_real_block {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ι → ℕ) (X : (i : ι) → Ω → Coordinates (d i)) {A α : ℝ} (hα : 0 ≤ α)
    (hReal : ∀ (a : (i : ι) → Fin (d i) → ℝ), (∑ i, realRowEnergy (a i)) = 1 →
      ∀ z : ℂ, HasPowerSmallBall μ
        (fun ω => ((∑ i, realCoordinateProjection (a i) (X i ω) : ℝ) : ℂ)-z) A α)
    (a : (i : ι) → Fin (d i) → ℂ) (ha : (∑ i, coefficientEnergy (a i)) = 1) (z : ℂ) :
    HasPowerSmallBall μ (fun ω => (∑ i, coordinateLinearForm (a i) (fun j => X i ω j))-z)
      (max A 1 * 2^α) α := by
  have he := complex_block_part_energy d a
  rw [ha] at he
  by_cases hr : 1/4 ≤ ∑ i, realRowEnergy (fun j => (a i j).re)
  · apply complex_smallBall_from_real_block_projection μ d X hα hReal _ hr _ z.re
    intro ω
    have hh := Complex.abs_re_le_norm ((∑ i, coordinateLinearForm (a i) (fun j => X i ω j))-z)
    simpa only [Complex.sub_re,complex_block_real_part] using hh
  · have him : 1/4 ≤ ∑ i, realRowEnergy (fun j => (a i j).im) := by linarith
    apply complex_smallBall_from_real_block_projection μ d X hα hReal _ him _ z.im
    intro ω
    have hh := Complex.abs_im_le_norm ((∑ i, coordinateLinearForm (a i) (fun j => X i ω j))-z)
    simpa only [Complex.sub_im,complex_block_imag_part] using hh

end EllipticLaw
