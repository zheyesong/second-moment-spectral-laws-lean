module

public import EllipticLaw.Appendix.GaussianCharacteristicSquare

/-! # Uniform finite-window square bounds for bounded-density characteristic functions -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def squareWindowVariance (r : ℝ) : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩

theorem squareWindowVariance_coe (r : ℝ) : (squareWindowVariance r : ℝ) = r ^ 2 := rfl

theorem gaussian_window_density_lower {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r) :
    1 ≤ (Real.sqrt (2 * Real.pi * r ^ 2) * Real.exp (1 / 2)) *
      gaussianPDFReal 0 (squareWindowVariance r) t := by
  have hs : 0 < Real.sqrt (2 * Real.pi * r ^ 2) := by positivity
  have ht2 : t ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he : (Real.sqrt (2 * Real.pi * r ^ 2) * Real.exp (1 / 2)) *
      gaussianPDFReal 0 (squareWindowVariance r) t =
      Real.exp (1 / 2 - t ^ 2 / (2 * r ^ 2)) := by
    rw [gaussianPDFReal_def]
    simp only [squareWindowVariance_coe, sub_zero]
    rw [Real.exp_sub]
    rw [show -t ^ 2 / (2 * r ^ 2) = -(t ^ 2 / (2 * r ^ 2)) by ring, Real.exp_neg, div_eq_mul_inv]
    field_simp
    <;> ring
  rw [he]
  apply Real.one_le_exp_iff.mpr
  have hh := (div_le_div_of_nonneg_right ht2 (show 0 ≤ 2 * r ^ 2 by positivity))
  have hhalf : r ^ 2 / (2 * r ^ 2) = (1 / 2 : ℝ) := by field_simp
  rw [hhalf] at hh
  linarith

theorem volume_window_le_gaussian {r : ℝ} (hr : 0 < r) :
    (volume : Measure ℝ).restrict (Set.Icc (-r) r) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * r ^ 2) * Real.exp (1 / 2)) •
        gaussianReal 0 (squareWindowVariance r) := by
  have hv : (squareWindowVariance r) ≠ 0 := by
    intro he
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    simp only [squareWindowVariance_coe, NNReal.coe_zero] at hh
    have hp : 0 < r ^ 2 := sq_pos_of_pos hr
    linarith
  rw [← withDensity_indicator_one (μ := (volume : Measure ℝ)) measurableSet_Icc,
    gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [] with t
  simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF_def]
  by_cases ht : t ∈ Set.Icc (-r) r
  · rw [Set.indicator_of_mem ht, ← ENNReal.ofReal_mul (by positivity)]
    have hh := gaussian_window_density_lower hr (abs_le.mpr ht)
    simpa only [ENNReal.ofReal_one, Pi.one_apply] using! ENNReal.ofReal_le_ofReal hh
  · rw [Set.indicator_of_notMem ht]
    positivity

theorem characteristic_square_window_density_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Icc (-r) r, ‖charFun μ t‖ ^ 2) ≤
      (2 * Real.pi * Real.exp (1 / 2)) * (D : ℝ) * μ.real Set.univ := by
  let v : ℝ≥0 := squareWindowVariance r
  let C := Real.sqrt (2 * Real.pi * r ^ 2) * Real.exp (1 / 2)
  have hv : 0 < (v : ℝ) := by rw [show (v : ℝ) = r ^ 2 from squareWindowVariance_coe r]; positivity
  have hi := characteristic_square_integrable_finite_measure μ (gaussianReal 0 v)
  have his := hi.smul_measure (by exact ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ∞)
  calc
    _ ≤ ∫ t, ‖charFun μ t‖ ^ 2 ∂(ENNReal.ofReal C • gaussianReal 0 v) :=
      integral_mono_measure (volume_window_le_gaussian hr) (ae_of_all _ fun t => sq_nonneg _) his
    _ = C * (∫ t, ‖charFun μ t‖ ^ 2 ∂gaussianReal 0 v) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by dsimp [C]; positivity), smul_eq_mul]
    _ ≤ C * (μ.real Set.univ * (D : ℝ) * Real.sqrt (Real.pi / ((v : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left (gaussian_characteristic_square_density_bound μ hD v hv)
        (by dsimp [C]; positivity)
    _ = _ := by
      have he : Real.sqrt (2 * Real.pi * r ^ 2) * Real.sqrt (Real.pi / (r ^ 2 / 2)) = 2 * Real.pi := by
        rw [← Real.sqrt_mul (by positivity)]
        have hh : (2 * Real.pi * r ^ 2) * (Real.pi / (r ^ 2 / 2)) = (2 * Real.pi) ^ 2 := by
          field_simp
          <;> ring
        rw [hh, Real.sqrt_sq (by positivity)]
      have hvEq : (v : ℝ) = r ^ 2 := squareWindowVariance_coe r
      rw [hvEq]
      dsimp only [C]
      calc
        _ = (Real.sqrt (2 * Real.pi * r ^ 2) * Real.sqrt (Real.pi / (r ^ 2 / 2))) *
            Real.exp (1 / 2) * (D : ℝ) * μ.real Set.univ := by ring
        _ = _ := by rw [he]

theorem characteristic_fourth_window_density_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Icc (-r) r, ‖charFun μ t‖ ^ 4) ≤
      (2 * Real.pi * Real.exp (1 / 2)) * (D : ℝ) * μ.real Set.univ ^ 3 := by
  have hi : IntegrableOn (fun t => ‖charFun μ t‖ ^ 4) (Set.Icc (-r) r) := by
    apply Integrable.of_bound (by fun_prop) (μ.real Set.univ ^ 4)
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖charFun μ t‖ ^ 4)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := μ) t) 4
  have hs := characteristic_square_integrable_finite_measure μ (volume.restrict (Set.Icc (-r) r))
  calc
    _ ≤ ∫ t in Set.Icc (-r) r, μ.real Set.univ ^ 2 * ‖charFun μ t‖ ^ 2 := by
      apply integral_mono hi (hs.const_mul _)
      intro t
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := μ) t) 2
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖charFun μ t‖)]
    _ = μ.real Set.univ ^ 2 * ∫ t in Set.Icc (-r) r, ‖charFun μ t‖ ^ 2 := integral_const_mul _ _
    _ ≤ μ.real Set.univ ^ 2 * ((2 * Real.pi * Real.exp (1 / 2)) * (D : ℝ) * μ.real Set.univ) :=
      mul_le_mul_of_nonneg_left (characteristic_square_window_density_bound μ hD hr) (sq_nonneg _)
    _ = _ := by ring

end EllipticLaw
