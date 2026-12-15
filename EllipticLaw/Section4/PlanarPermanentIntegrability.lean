module

public import EllipticLaw.Section4.PlanarDysonIntegrability

/-! # Local integrability of the permanent pressure and its positive Dyson excess -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowLogPressureUpper (S : Profile ι) (a : ι → ℂ) (z : ℂ) : ℝ :=
  (∑ i, Real.log (1 + rowVarianceSum S i + diagonalActivity a z i)) / (2 * Fintype.card ι)

theorem rowLogPressureUpper_continuous (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) : Continuous (rowLogPressureUpper S a) := by
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  have hc : Continuous (fun z : ℂ => 1 + rowVarianceSum S i + diagonalActivity a z i) := by
    unfold diagonalActivity
    fun_prop
  exact hc.log (fun z => (by
    change 0 < 1 + rowVarianceSum S i + ‖z - a i‖ ^ 2
    linarith [rowVarianceSum_nonneg S hS i, sq_nonneg ‖z - a i‖] :
      0 < 1 + rowVarianceSum S i + diagonalActivity a z i).ne')

theorem permanentPressure_sandwich_ae (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) : ∀ᵐ z ∂(volume : Measure ℂ),
    diagonalLogPressure a z ≤ permanentPressure S a z ∧ permanentPressure S a z ≤ rowLogPressureUpper S a z := by
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  have hz' (i : ι) : z ≠ a i := by
    intro he
    have hi := hz i
    simp only [diagonalActivity, he, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), lt_self_iff_false] at hi
  have hb := permanentPressure_bounds S hS a hz'
  refine ⟨hb.1, hb.2.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
  apply Finset.sum_le_sum
  intro i _
  apply Real.log_le_log (add_pos_of_nonneg_of_pos (rowVarianceSum_nonneg S hS i) (hz i))
  change rowVarianceSum S i + diagonalActivity a z i ≤ 1 + rowVarianceSum S i + diagonalActivity a z i
  linarith

theorem permanentPressure_integrableOn_ball (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) :
    IntegrableOn (permanentPressure S a) (Metric.ball (0 : ℂ) R) := by
  have hu : IntegrableOn (rowLogPressureUpper S a) (Metric.ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)
      (rowLogPressureUpper_continuous S a hS).continuousOn).mono_set Metric.ball_subset_closedBall
  exact integrable_of_real_sandwich (permanentPressure_measurable S a).aestronglyMeasurable.restrict
    (diagonalLogPressure_integrableOn_ball a R) hu (ae_restrict_of_ae (permanentPressure_sandwich_ae S a hS))

def positiveDysonPressureExcess (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) : ℝ :=
  max 0 (permanentPressure S a z - dysonProfilePotential S a hS z)

theorem positiveDysonPressureExcess_nonneg (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) : 0 ≤ positiveDysonPressureExcess S a hS z := le_max_left _ _

theorem positiveDysonPressureExcess_integrableOn_ball (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) :
    IntegrableOn (positiveDysonPressureExcess S a hS) (Metric.ball (0 : ℂ) R) := by
  have hh := ((permanentPressure_integrableOn_ball S a hS R).sub
    (dysonProfilePotential_integrableOn_ball S a hS R)).pos_part
  change Integrable (fun z => max 0 (permanentPressure S a z - dysonProfilePotential S a hS z))
    ((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) R))
  simpa only [max_comm] using! hh

end EllipticLaw.Section4
