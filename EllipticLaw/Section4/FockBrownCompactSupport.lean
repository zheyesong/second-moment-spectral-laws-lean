module
public import EllipticLaw.Section4.FockBrownPointwisePotential
public import EllipticLaw.Section4.DysonExteriorNormalization
public import EllipticLaw.Section4.LogPotentialCompactSupport

/-! # Exact exterior potential and compact support of the canonical Brown law -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def fockBrownSupportRadius (S : Profile ι) (a : ι → ℂ) : ℝ :=
  (∑ i, ‖a i‖) + (∑ i, ∑ j, S i j) + 2

theorem fockBrownSupportRadius_pos (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    0 < fockBrownSupportRadius S a := by
  have hA : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM : 0 ≤ ∑ i, ∑ j, S i j := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hS i j))
  dsimp only [fockBrownSupportRadius]
  linarith

theorem fockBrownSupportRadius_norm_lt (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (i : ι) :
    ‖a i‖ < fockBrownSupportRadius S a := by
  have hA := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖a i‖)
    (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
  have hM : 0 ≤ ∑ i, ∑ j, S i j := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hS i j))
  dsimp only [fockBrownSupportRadius]
  linarith

theorem fockBrown_exterior_activities (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : fockBrownSupportRadius S a ≤ ‖z‖) :
    (∀ i, 0 < diagonalActivity a z i) ∧ (∀ i, (∑ j, S i j) ≤ diagonalActivity a z i) := by
  let M := ∑ i, ∑ j, S i j
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hS i j))
  have hlarge (i : ι) : M + 2 ≤ ‖z - a i‖ := by
    have hA := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖a i‖)
      (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    have hT := norm_sub_le (z - a i) (-a i)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hT
    change (∑ i, ‖a i‖) + M + 2 ≤ ‖z‖ at hz
    linarith
  constructor
  · intro i
    exact sq_pos_of_pos (by linarith [hlarge i] : 0 < ‖z - a i‖)
  · intro i
    have hRow : (∑ j, S i j) ≤ M := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∑ j, S i j) (fun i _ => Finset.sum_nonneg (fun j _ => hS i j)) (Finset.mem_univ i)
    change (∑ j, S i j) ≤ ‖z - a i‖ ^ 2
    have hNorm : 1 ≤ ‖z - a i‖ := by linarith [hlarge i]
    nlinarith [mul_nonneg (norm_nonneg (z - a i)) (sub_nonneg.mpr hNorm), hlarge i]

theorem fockBrownMeasure_exterior_potential (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : fockBrownSupportRadius S a ≤ ‖z‖) :
    measureLogPotential (fockBrownMeasure S hS a) z = (∑ i, Real.log ‖z - a i‖) / Fintype.card ι := by
  obtain ⟨hq, hRows⟩ := fockBrown_exterior_activities S hS a z hz
  rw [fockBrownMeasure_potential_eq_dyson S hS a z hq,
    zeroHeightDysonPotential_eq_log_of_row_bound S _ hS hq hRows]
  simp_rw [diagonalActivity, Real.log_pow]
  rw [← Finset.mul_sum]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem fockBrownMeasure_exterior_circle_mean (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) :
    (∫ θ, measureLogPotential (fockBrownMeasure S hS a) (circleMap 0 (fockBrownSupportRadius S a) θ)
      ∂uniformAngleMeasure) = Real.log (fockBrownSupportRadius S a) := by
  let r := fockBrownSupportRadius S a
  have hr : 0 < r := fockBrownSupportRadius_pos S hS a
  have he (θ : ℝ) := fockBrownMeasure_exterior_potential S hS a (circleMap 0 r θ)
    (by rw [norm_circleMap_zero, abs_of_pos hr])
  change (∫ θ, measureLogPotential (fockBrownMeasure S hS a) (circleMap 0 r θ) ∂uniformAngleMeasure) = Real.log r
  simp_rw [he]
  rw [integral_div, integral_finset_sum]
  · have hi (i : ι) : (∫ θ, Real.log ‖circleMap 0 r θ - a i‖ ∂uniformAngleMeasure) = Real.log r := by
      rw [integral_circle_log_kernel_angle (a i) hr, max_eq_left (fockBrownSupportRadius_norm_lt S hS a i).le]
    simp_rw [hi]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)
  · intro i _
    exact circle_log_kernel_angle_integrable (a i) r

theorem fockBrownMeasure_compact_support (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    (fockBrownMeasure S hS a : Measure ℂ) (Metric.closedBall 0 (fockBrownSupportRadius S a))ᶜ = 0 :=
  compactlySupported_of_exterior_circle_mean _ (fockBrownMeasure_logMoment S hS a)
    (fockBrownSupportRadius_pos S hS a) (fockBrownMeasure_exterior_circle_mean S hS a)

theorem fockBrownMeasure_ae_norm_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∀ᵐ w ∂(fockBrownMeasure S hS a : Measure ℂ), ‖w‖ ≤ fockBrownSupportRadius S a :=
  ae_norm_le_of_exterior_circle_mean _ (fockBrownMeasure_logMoment S hS a)
    (fockBrownSupportRadius_pos S hS a) (fockBrownMeasure_exterior_circle_mean S hS a)

end EllipticLaw.Section4
