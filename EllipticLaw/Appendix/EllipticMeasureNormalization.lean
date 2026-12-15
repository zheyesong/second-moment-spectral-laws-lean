module

public import EllipticLaw.Model

/-! # The target ellipse measure is a probability measure -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipse_isOpen (ρ : ℝ) : IsOpen (ellipse ρ) := by
  apply isOpen_lt
  · fun_prop
  · fun_prop

theorem ellipse_zero_mem (ρ : ℝ) : (0 : ℂ) ∈ ellipse ρ := by
  simp [ellipse]

theorem ellipse_subset_closedBall_three {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ellipse ρ ⊆ Metric.closedBall (0 : ℂ) 3 := by
  intro z hz
  change z.re ^ 2 / (1 + ρ) ^ 2 + z.im ^ 2 / (1 - ρ) ^ 2 < 1 at hz
  have hA : 0 < (1 + ρ) ^ 2 := sq_pos_of_pos (by linarith)
  have hB : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
  have hx : z.re ^ 2 < (1 + ρ) ^ 2 := (div_lt_one hA).mp
    (lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hB.le)) hz)
  have hy : z.im ^ 2 < (1 - ρ) ^ 2 := (div_lt_one hB).mp
    (lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hA.le)) hz)
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ, mul_self_le_mul_self hρ hρ1.le]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z]

theorem ellipse_volume_pos (ρ : ℝ) : 0 < volume (ellipse ρ) :=
  (ellipse_isOpen ρ).measure_pos volume ⟨0, ellipse_zero_mem ρ⟩

theorem ellipse_volume_ne_top {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    volume (ellipse ρ) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono (ellipse_subset_closedBall_three hρ hρ1))
    (isCompact_closedBall (0 : ℂ) 3).measure_lt_top).ne

theorem horizontalEllipticMeasure_probability {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (horizontalEllipticMeasure ρ) := by
  constructor
  rw [horizontalEllipticMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ellipse_volume_pos ρ).ne' (ellipse_volume_ne_top hρ hρ1)

theorem ellipticMeasure_probability {τ : ℂ} (hτ : ‖τ‖ < 1) :
    IsProbabilityMeasure (ellipticMeasure τ) := by
  have := horizontalEllipticMeasure_probability (norm_nonneg τ) hτ
  unfold ellipticMeasure
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem horizontalEllipticPotential_measurable {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Measurable (horizontalEllipticPotential ρ) := by
  have := horizontalEllipticMeasure_probability hρ hρ1
  have hm : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) :=
    (measurable_fst.sub measurable_snd).norm.log
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

end EllipticLaw
