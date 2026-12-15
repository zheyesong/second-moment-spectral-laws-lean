module

public import EllipticLaw.Appendix.LargeLinearCoefficient

/-! # Appendix A.3: coefficient-uniform linear concentration in dimensions at most four -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem linear_projection_probability_delta_bound {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : Integrable realCoordinateSquareSum μ)
    (a : Fin (n + 1) → ℂ) (ha : coefficientEnergy a = 1) (w : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {x | ‖coordinateLinearForm a x - w‖ ≤ δ ^ 5} ≤
      (32 * (D : ℝ) + ∫ x, realCoordinateSquareSum x ∂μ) * δ ^ 2 := by
  obtain ⟨i, hi⟩ := exists_large_linear_coefficient hn a ha
  have hai : a i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hi)
  let R := δ⁻¹
  let M := ∫ x, realCoordinateSquareSum x ∂μ
  have hR : 0 < R := inv_pos.mpr hδ
  have hRδ : R * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have hR1 : 1 ≤ R := by
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hR.le]
  have hlin : 2 * δ ^ 5 / ‖a i‖ ≤ 4 * δ ^ 5 := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hai)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ 4 * δ ^ 5 by positivity)]
  have hpow : (2 * R) ^ n ≤ (2 * R) ^ 3 := pow_le_pow_right₀ (by linarith) hn
  have hvolume : (2 * R) ^ n * (2 * δ ^ 5 / ‖a i‖) ≤ 32 * δ ^ 2 := by
    calc
      _ ≤ (2 * R) ^ n * (4 * δ ^ 5) := mul_le_mul_of_nonneg_left hlin (by positivity)
      _ ≤ (2 * R) ^ 3 * (4 * δ ^ 5) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by dsimp only [R]; field_simp [hδ.ne']; norm_num
  have hv : volume (realCoordinateCube (n + 1) R ∩ {x | ‖coordinateLinearForm a x - w‖ ≤ δ ^ 5}) ≤
      ENNReal.ofReal (32 * δ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal (2 * δ ^ 5 / ‖a i‖) :=
        coordinate_slab_cube_volume_le a i hai w R (δ ^ 5)
      _ = ENNReal.ofReal ((2 * R) ^ n * (2 * δ ^ 5 / ‖a i‖)) := by
        rw [← ENNReal.ofReal_pow (show 0 ≤ 2 * R by positivity) n,
          ← ENNReal.ofReal_mul (show 0 ≤ (2 * R) ^ n by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hvolume
  have hp := coordinate_density_cube_probability_bound μ hD hμ _ hR
    (show 0 ≤ 32 * δ ^ 2 by positivity) hv
  have htail : M / R ^ 2 = M * δ ^ 2 := by dsimp only [R]; field_simp [hδ.ne']
  change μ.real _ ≤ (D : ℝ) * (32 * δ ^ 2) + M / R ^ 2 at hp
  change μ.real _ ≤ (32 * (D : ℝ) + M) * δ ^ 2
  rw [htail] at hp
  nlinarith

/-- A normalized linear form has the paper's `2/5` concentration exponent.
The same bound holds for every complex shift, with no dependence on the coefficients. -/
theorem linear_projection_powerSmallBall {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : Integrable realCoordinateSquareSum μ)
    (a : Fin (n + 1) → ℂ) (ha : coefficientEnergy a = 1) (w : ℂ) :
    HasPowerSmallBall μ (fun x => coordinateLinearForm a x - w)
      (32 * (D : ℝ) + ∫ x, realCoordinateSquareSum x ∂μ) (2 / 5) := by
  intro s hs hs1
  let δ := s ^ (1 / 5 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hs _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hs.le hs1.le (by norm_num)
  have hδ5 : δ ^ 5 = s := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hδ2 : δ ^ 2 = s ^ (2 / 5 : ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hp := linear_projection_probability_delta_bound hn μ hD hμ a ha w hδ hδ1
  rw [hδ5, hδ2] at hp
  rw [← ofReal_measureReal (μ := μ) (s := {x | ‖coordinateLinearForm a x - w‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal hp

end EllipticLaw
