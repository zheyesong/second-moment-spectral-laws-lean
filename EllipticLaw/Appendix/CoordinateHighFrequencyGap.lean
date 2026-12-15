module

public import EllipticLaw.Appendix.TruncatedCharacteristicGap
public import EllipticLaw.Appendix.TruncatedProjectionDensity
public import EllipticLaw.Appendix.CoordinateProjectionSmallBall
public import EllipticLaw.Appendix.RealProjectionNormalization

/-! # Uniform high-frequency gaps for bounded-density coordinate blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realCoordinateForm_cube_bound {n : ℕ} (hn : n ≤ 3)
    (l : Fin (n + 1) → ℝ) (hl : realRowEnergy l = 1)
    {R : ℝ} (hR : 0 ≤ R) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ realCoordinateCube (n + 1) R) : |realCoordinateForm l x| ≤ 2 * R := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ l x
  change realCoordinateForm l x ^ 2 ≤ realRowEnergy l * realCoordinateSquareSum x at hs
  rw [hl, one_mul] at hs
  have hx2 : ∀ i, x i ^ 2 ≤ R ^ 2 := by
    intro i
    have hh := hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  have hsum : realCoordinateSquareSum x ≤ (n + 1 : ℕ) * R ^ 2 := by
    exact (Finset.sum_le_sum (fun i _ => hx2 i)).trans_eq (by simp)
  have hnR : (n + 1 : ℝ) ≤ 4 := by exact_mod_cast (show n + 1 ≤ 4 by omega)
  have hlast : (n + 1 : ℕ) * R ^ 2 ≤ 4 * R ^ 2 := by
    push_cast
    exact mul_le_mul_of_nonneg_right hnR (sq_nonneg R)
  nlinarith [sq_abs (realCoordinateForm l x), abs_nonneg (realCoordinateForm l x)]

theorem coordinate_projection_truncated_density {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) {D : ℝ≥0}
    (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (l : Fin (n + 1) → ℝ) (hl : realRowEnergy l = 1)
    {R : ℝ} (hR : 1 ≤ R) :
    (μ.restrict (realCoordinateCube (n + 1) R)).map (realCoordinateForm l) ≤
      ENNReal.ofReal (16 * (D : ℝ) * R ^ 3) • volume.restrict (Set.Icc (-2 * R) (2 * R)) := by
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  have hc : coefficientEnergy (fun i => (l i : ℂ)) = 1 := by
    rwa [← realRowEnergy_eq_complex]
  obtain ⟨i, hi⟩ := exists_large_linear_coefficient hn _ hc
  have hiR : 1 / 2 ≤ |l i| := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hi
  have hne : l i ≠ 0 := by intro he; rw [he, abs_zero] at hiR; norm_num at hiR
  let nu := (μ.restrict (realCoordinateCube (n + 1) R)).map (realCoordinateForm l)
  have hnu : nu ≤ ENNReal.ofReal (16 * (D : ℝ) * R ^ 3) • volume := by
    have h0 := Measure.map_mono
      (Measure.restrict_mono_measure hD (realCoordinateCube (n + 1) R)) hf
    rw [Measure.restrict_smul, Measure.map_smul _ hf.aemeasurable] at h0
    have h1 := smul_le_smul_left (D : ℝ≥0∞) (coordinate_projection_cube_map_density l i hne R)
    have hcoeff : (D : ℝ≥0∞) *
        (ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal |(l i)⁻¹|) ≤
        ENNReal.ofReal (16 * (D : ℝ) * R ^ 3) := by
      have hinv : |(l i)⁻¹| ≤ 2 := by
        rw [abs_inv]
        rw [inv_eq_one_div]
        exact (div_le_iff₀ (abs_pos.mpr hne)).mpr (by linarith)
      have hp : (2 * R) ^ n ≤ (2 * R) ^ 3 :=
        pow_le_pow_right₀ (by linarith) hn
      have hh : (D : ℝ) * ((2 * R) ^ n * |(l i)⁻¹|) ≤ 16 * (D : ℝ) * R ^ 3 := by
        have hh1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (2 * R) ^ n by positivity)
        have hh2 := mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [mul_le_mul_of_nonneg_left (hh1.trans hh2) D.coe_nonneg]
      simpa only [← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * R),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * R) ^ n),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg] using
        ENNReal.ofReal_le_ofReal hh
    apply h0.trans
    apply h1.trans
    rw [smul_smul]
    apply Measure.le_iff.mpr
    intro A _
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
  have hmem : ∀ᵐ y ∂nu, y ∈ Set.Icc (-2 * R) (2 * R) := by
    apply (ae_map_iff hf.aemeasurable (by measurability)).mpr
    filter_upwards [ae_restrict_mem (realCoordinateCube_measurable (n + 1) R)] with x hx
    have hh := realCoordinateForm_cube_bound hn l hl (by linarith) hx
    simpa only [neg_mul] using! abs_le.mp hh
  have heq := Measure.restrict_eq_self_of_ae_mem hmem
  change nu ≤ _
  rw [← heq]
  exact (Measure.restrict_mono_measure hnu _).trans_eq (Measure.restrict_smul ..)

theorem coordinate_highFrequency_gap {D : ℝ≥0} {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 →
      ∀ t : ℝ, T ≤ |t| → ‖charFun (μ.map (realCoordinateForm l)) t‖ ≤ Real.exp (-c) := by
  let R : ℝ := 2 * Real.sqrt (M + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRsq : R ^ 2 = 4 * (M + 1) := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hR1 : 1 ≤ R := by nlinarith
  let B : ℝ≥0 := ⟨16 * (D : ℝ) * R ^ 3, by positivity⟩
  obtain ⟨c, hc, hgap⟩ := highFrequency_gap_of_truncated_density (D := B)
    (R := 2 * R) (by positivity) hT
  refine ⟨c, hc, ?_⟩
  intro n hn μ _ hd hi hm l hl t ht
  apply hgap μ (realCoordinateForm l) (by unfold realCoordinateForm; fun_prop)
    (realCoordinateCube (n + 1) R) (realCoordinateCube_measurable _ _) ?_ ?_ t ht
  · have hh := coordinateCube_complement_secondMoment_bound μ hi hR
    apply hh.trans
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    rw [hRsq]
    linarith
  · have hB : (B : ℝ≥0∞) = ENNReal.ofReal (16 * (D : ℝ) * R ^ 3) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hB]
    simpa only [neg_mul] using coordinate_projection_truncated_density hn μ hd l hl hR1

end EllipticLaw
