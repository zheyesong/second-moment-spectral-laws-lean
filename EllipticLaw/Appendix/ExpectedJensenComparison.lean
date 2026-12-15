module

public import EllipticLaw.Appendix.BernsteinJensenGap
public import EllipticLaw.Appendix.JensenGapRate
public import EllipticLaw.Appendix.FourthMomentMeanDeviation

/-! # The expected pressure comparison (3.10) from the concentration bounds (3.9) -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_normalized_error_le_mean_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hiY : Integrable Y μ)
    {N p : ℝ} (hN : 0 < N) (hp : (∫ x, Y x ∂μ) / N ≤ p) :
    (∫ x, |Y x / N - p| ∂μ) ≤
      (∫ x, |Y x - ∫ y, Y y ∂μ| ∂μ) / N + (p - (∫ x, Y x ∂μ) / N) := by
  let m := ∫ x, Y x ∂μ
  have hZ : Integrable (fun x => |Y x - m|) μ := (hiY.sub (integrable_const m)).abs
  have hiL : Integrable (fun x => |Y x / N - p|) μ := ((hiY.div_const N).sub (integrable_const p)).abs
  have hiR : Integrable (fun x => |Y x - m| / N + (p - m / N)) μ :=
    (hZ.div_const N).add (integrable_const _)
  have hpoint (x : Ω) : |Y x / N - p| ≤ |Y x - m| / N + (p - m / N) := by
    have hh := abs_sub ( (Y x - m) / N) (p - m / N)
    rw [abs_div, abs_of_pos hN, abs_of_nonneg (sub_nonneg.mpr hp)] at hh
    have he : (Y x - m) / N - (p - m / N) = Y x / N - p := by ring
    rwa [he] at hh
  have hh := integral_mono hiL hiR hpoint
  rw [integral_add (hZ.div_const N) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at hh
  exact hh

theorem expected_jensen_comparison_of_concentration (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ),
      Measurable Y → Integrable Y μ →
      Integrable (fun x => Real.exp (2 * Y x)) μ → Integrable (fun x => Real.exp (4 * Y x)) μ →
      ∀ N : ℝ, 1 ≤ N →
      (∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ Y x - ∫ y, Y y ∂μ} ≤
        2 * Real.exp (-c * min (s ^ 2 / N) s)) →
      Integrable (fun x => (Y x - ∫ y, Y y ∂μ) ^ 4) μ →
      (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 4 ∂μ) ≤ C * N ^ 2 →
      let r := (Real.log (mgf Y μ 4) - 2 * Real.log (mgf Y μ 2)) / N
      (∫ x, |Y x / N - Real.log (mgf Y μ 2) / (2 * N)| ∂μ) ≤
        K * (Real.sqrt r + r + 1 / Real.sqrt N) := by
  obtain ⟨K, hK, hrate⟩ := normalized_jensen_gap_rate c (Real.log 2 / 2) (Real.log 8) hc
    (by positivity) (Real.log_nonneg (by norm_num))
  refine ⟨K + Real.sqrt (Real.sqrt C), by positivity, ?_⟩
  intro Ω _ μ _ Y hY hiY hi2 hi4 N hN htail hi4c h4c r
  have hN0 : 0 < N := by linarith
  let gap := Real.log (mgf Y μ 2) / 2 - ∫ x, Y x ∂μ
  have hb := bernstein_jensen_gap_bound μ hY hiY hi2 hi4 hc hN0 htail
  have hr : 0 ≤ r := div_nonneg (log_mgf_four_sub_twice_log_mgf_two_nonneg μ hi2 hi4) hN0.le
  have hNr : N * r = Real.log (mgf Y μ 4) - 2 * Real.log (mgf Y μ 2) := by
    dsimp only [r]
    field_simp [hN0.ne']
  have hgap : gap / N ≤ K * (Real.sqrt r + r + 1 / Real.sqrt N) := by
    apply hrate N r gap hN hr
    rw [hNr]
    exact hb.2
  have hp : (∫ x, Y x ∂μ) / N ≤ Real.log (mgf Y μ 2) / (2 * N) := by
    have hh : (∫ x, Y x ∂μ) ≤ Real.log (mgf Y μ 2) / 2 := by linarith [hb.1]
    convert div_le_div_of_nonneg_right hh hN0.le using 1
    ring
  have he := expected_normalized_error_le_mean_gap μ hiY hN0 hp
  have hdev := integral_abs_le_dimension_fourth_root μ
    (hiY.sub (integrable_const _)) hi4c hC.le hN0.le h4c
  have hdevN : (∫ x, |Y x - ∫ y, Y y ∂μ| ∂μ) / N ≤ Real.sqrt (Real.sqrt C) / Real.sqrt N := by
    have hh := div_le_div_of_nonneg_right hdev hN0.le
    rw [mul_div_assoc, Real.sqrt_div_self'] at hh
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_one, one_mul] using! hh
  have hgapEq : Real.log (mgf Y μ 2) / (2 * N) - (∫ x, Y x ∂μ) / N = gap / N := by
    dsimp [gap]
    ring
  rw [hgapEq] at he
  have hR : 1 / Real.sqrt N ≤ Real.sqrt r + r + 1 / Real.sqrt N := by linarith [Real.sqrt_nonneg r]
  have hscale := mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg (Real.sqrt C))
  calc
    _ ≤ (∫ x, |Y x - ∫ y, Y y ∂μ| ∂μ) / N + gap / N := he
    _ ≤ Real.sqrt (Real.sqrt C) / Real.sqrt N + K * (Real.sqrt r + r + 1 / Real.sqrt N) :=
      add_le_add hdevN hgap
    _ ≤ Real.sqrt (Real.sqrt C) * (Real.sqrt r + r + 1 / Real.sqrt N) +
        K * (Real.sqrt r + r + 1 / Real.sqrt N) := by
      gcongr
      simpa only [div_eq_mul_inv, one_mul] using! hscale
    _ = _ := by ring

end EllipticLaw
