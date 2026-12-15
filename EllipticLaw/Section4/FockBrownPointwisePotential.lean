module
public import EllipticLaw.Section4.FockBrownComparisons
public import EllipticLaw.Section4.ZeroHeightPotentialContinuity
public import EllipticLaw.Section4.PointwisePotentialRecovery

/-! # Pointwise Brown-potential identification and the Dyson bounds away from diagonal centers -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrownMeasure_log_integrable_off_centers (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z) :
    Integrable (fun w => Real.log ‖z - w‖) (fockBrownMeasure S hS a) :=
  (measureLogPotential_eq_continuous_representative _ (fockBrownMeasure_logMoment S hS a)
    _ (fockZeroHeightLogPotentialRepresentative_measurable S hS a)
    (fockBrownMeasure_potential_ae S hS a) z
    (fockZeroHeightLogPotentialRepresentative_continuousAt S hS a z hz)).1

theorem fockBrownMeasure_potential_off_centers (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z) :
    measureLogPotential (fockBrownMeasure S hS a) z = fockZeroHeightLogPotentialRepresentative S a z :=
  (measureLogPotential_eq_continuous_representative _ (fockBrownMeasure_logMoment S hS a)
    _ (fockZeroHeightLogPotentialRepresentative_measurable S hS a)
    (fockBrownMeasure_potential_ae S hS a) z
    (fockZeroHeightLogPotentialRepresentative_continuousAt S hS a z hz)).2

theorem fockBrownMeasure_potential_eq_dyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i) :
    measureLogPotential (fockBrownMeasure S hS a) z =
      zeroHeightDysonPotential S (diagonalActivity a z) hS hz / (2 * Fintype.card ι) := by
  have hne (i : ι) : a i ≠ z := by
    intro he
    have h := hz i
    simp [diagonalActivity, he] at h
  rw [fockBrownMeasure_potential_off_centers S hS a z hne]
  exact fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz

theorem fockBrownMeasure_cfc_limit_off_centers (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => fockRegularizedLogPotential S a (η n) z) atTop
      (nhds (measureLogPotential (fockBrownMeasure S hS a) z)) := by
  rw [fockBrownMeasure_potential_off_centers S hS a z hz]
  exact fockRegularizedLogPotential_tendsto_zeroHeight S hS a z hz η hη hlim

theorem fockBrownMeasure_dyson_permanent_bounds (S x : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i) (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S (diagonalActivity a z) x ≤
      (2 * Fintype.card ι) * measureLogPotential (fockBrownMeasure S hS a) z ∧
    measureLogPotential (fockBrownMeasure S hS a) z ≤ permanentPressure S a z := by
  rw [fockBrownMeasure_potential_eq_dyson S hS a z hz]
  have hN : (2 * Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN]
  exact ⟨zeroHeightDysonPotential_variational_upper hS hz hx,
    div_le_div_of_nonneg_right (zeroHeightDysonPotential_le_log_permanent S _ hS hz) (by positivity)⟩

theorem fockBrownMeasure_profile_mono (S T : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hST : ∀ i j, S i j ≤ T i j) (a : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i) :
    measureLogPotential (fockBrownMeasure S hS a) z ≤
      measureLogPotential (fockBrownMeasure T (fun i j => (hS i j).trans (hST i j)) a) z := by
  rw [fockBrownMeasure_potential_eq_dyson S hS a z hz,
    fockBrownMeasure_potential_eq_dyson T (fun i j => (hS i j).trans (hST i j)) a z hz]
  exact div_le_div_of_nonneg_right (zeroHeightDysonPotential_profile_mono S T _ hS hST hz) (by positivity)

theorem fockBrownMeasure_activity_bounds (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a b : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i)
    (hab : ∀ i, diagonalActivity a z i ≤ diagonalActivity b z i) :
    0 ≤ measureLogPotential (fockBrownMeasure S hS b) z - measureLogPotential (fockBrownMeasure S hS a) z ∧
      measureLogPotential (fockBrownMeasure S hS b) z - measureLogPotential (fockBrownMeasure S hS a) z ≤
        (∑ i, Real.log (diagonalActivity b z i / diagonalActivity a z i)) / (2 * Fintype.card ι) := by
  rw [fockBrownMeasure_potential_eq_dyson S hS a z hz,
    fockBrownMeasure_potential_eq_dyson S hS b z (fun i => (hz i).trans_le (hab i)), ← sub_div]
  have h := zeroHeightDysonPotential_activity_ratio_bounds S _ _ hS hz hab
  exact ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

theorem fockBrownMeasure_rescaling_bounds (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i)
    (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ measureLogPotential (fockBrownMeasure S hS a) z -
      measureLogPotential (fockBrownMeasure (rescaleProfile S r c) (rescaleProfile_nonneg S hS r c) a) z ∧
    measureLogPotential (fockBrownMeasure S hS a) z -
      measureLogPotential (fockBrownMeasure (rescaleProfile S r c) (rescaleProfile_nonneg S hS r c) a) z ≤
        rescalingTotal r c / (2 * Fintype.card ι) := by
  rw [fockBrownMeasure_potential_eq_dyson S hS a z hz,
    fockBrownMeasure_potential_eq_dyson _ (rescaleProfile_nonneg S hS r c) a z hz, ← sub_div]
  have h := zeroHeightDysonPotential_rescaling_bounds S _ hS hz r c hr hc
  exact ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

end EllipticLaw.Section4
