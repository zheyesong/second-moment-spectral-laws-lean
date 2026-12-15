module

public import EllipticLaw.Appendix.DiagonalQuadraticSections
public import EllipticLaw.Appendix.CoordinateProjectionSmallBall

/-! # Appendix A.3: uniform one-block small balls for diagonal quadratic forms -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem diagonal_quadratic_probability_delta_bound {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : Integrable realCoordinateSquareSum μ)
    (h l : Fin (n + 1) → ℂ) (c : ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {x | ‖diagonalQuadraticForm h l c x‖ ≤ δ ^ 12} ≤
      (256 * (D : ℝ) + ∫ x, realCoordinateSquareSum x ∂μ) * δ ^ 2 := by
  obtain ⟨i, hsections⟩ := diagonal_quadratic_section_bound hn h l c henergy hδ hδ1
  let R := δ⁻¹
  let M := ∫ x, realCoordinateSquareSum x ∂μ
  have hR : 0 < R := inv_pos.mpr hδ
  have hRδ : R * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have hR1 : 1 ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hδ1 hR.le]
  have hpow : (2 * R) ^ n ≤ (2 * R) ^ 3 := pow_le_pow_right₀ (by linarith) hn
  have hvolume : (2 * R) ^ n * (32 * δ ^ 5) ≤ 256 * δ ^ 2 := by
    calc
      _ ≤ (2 * R) ^ 3 * (32 * δ ^ 5) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by dsimp only [R]; field_simp [hδ.ne']; norm_num
  have hv : volume (realCoordinateCube (n + 1) R ∩ {x | ‖diagonalQuadraticForm h l c x‖ ≤ δ ^ 12}) ≤
      ENNReal.ofReal (256 * δ ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal (32 * δ ^ 5) :=
        coordinate_cube_fiber_volume_bound (diagonalQuadraticForm h l c)
          (diagonalQuadraticForm_measurable h l c) i R (δ ^ 12) hsections
      _ = ENNReal.ofReal ((2 * R) ^ n * (32 * δ ^ 5)) := by
        rw [← ENNReal.ofReal_pow (show 0 ≤ 2 * R by positivity) n,
          ← ENNReal.ofReal_mul (show 0 ≤ (2 * R) ^ n by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hvolume
  have hp := coordinate_density_cube_probability_bound μ hD hμ _ hR
    (show 0 ≤ 256 * δ ^ 2 by positivity) hv
  have htail : M / R ^ 2 = M * δ ^ 2 := by dsimp only [R]; field_simp [hδ.ne']
  change μ.real _ ≤ (D : ℝ) * (256 * δ ^ 2) + M / R ^ 2 at hp
  change μ.real _ ≤ (256 * (D : ℝ) + M) * δ ^ 2
  rw [htail] at hp
  nlinarith

theorem diagonal_quadratic_powerSmallBall {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : Integrable realCoordinateSquareSum μ)
    (h l : Fin (n + 1) → ℂ) (c : ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1) :
    HasPowerSmallBall μ (diagonalQuadraticForm h l c)
      (256 * (D : ℝ) + ∫ x, realCoordinateSquareSum x ∂μ) (1 / 6) := by
  intro s hs hs1
  let δ := s ^ (1 / 12 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hs _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hs.le hs1.le (by norm_num)
  have hδ12 : δ ^ 12 = s := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hδ2 : δ ^ 2 = s ^ (1 / 6 : ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hp := diagonal_quadratic_probability_delta_bound hn μ hD hμ h l c henergy hδ hδ1
  rw [hδ12, hδ2] at hp
  rw [← ofReal_measureReal (μ := μ) (s := {x | ‖diagonalQuadraticForm h l c x‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal hp

end EllipticLaw
