module

public import EllipticLaw.Section5.FiniteProbabilityAverages
public import EllipticLaw.Section5.DiagonalDysonPotential

/-! # A diagonal variance profile has exactly the finite mixture of circular laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def diagonalCircularMixture (b : ι → ℝ) : ProbabilityMeasure ℂ :=
  finiteProbabilityAverage (fun i => circularRadiusLaw (b i))

theorem diagonalCircularMixture_ae_norm_le (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {B : ℝ} (hbB : ∀ i, b i ≤ B) :
    ∀ᵐ w ∂(diagonalCircularMixture b : Measure ℂ), ‖w‖ ≤ B := by
  apply finiteProbabilityAverage_ae_norm_le
  intro i
  filter_upwards [circularRadiusLaw_ae_norm_le (hb i)] with w hw
  exact hw.trans (hbB i)

theorem diagonalCircularMixture_potential (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (z : ℂ) (hz : z ≠ 0) :
    measureLogPotential (diagonalCircularMixture b) z =
      (∑ i, radialVariationalKernel (b i ^ 2) (‖z‖ ^ 2)) / (2 * Fintype.card ι : ℝ) := by
  change (∫ w, Real.log ‖z - w‖ ∂finiteProbabilityAverage (fun i => circularRadiusLaw (b i))) = _
  rw [finiteProbabilityAverage_integral _ _ (fun i => circularRadiusLaw_log_kernel_integrable (b i) z)]
  change (∑ i, measureLogPotential (circularRadiusLaw (b i)) z) / (Fintype.card ι : ℝ) = _
  simp_rw [circularRadiusLaw_potential_kernel (hb _) z hz]
  rw [← Finset.sum_div]
  ring

theorem diagonal_fockBrown_potential (b : ι → ℝ) (z : ℂ) (hz : z ≠ 0) :
    measureLogPotential (fockBrownMeasure (Matrix.diagonal (fun i => b i ^ 2))
      (diagonal_profile_nonneg _ (fun i => sq_nonneg (b i))) (fun _ => 0)) z =
        (∑ i, radialVariationalKernel (b i ^ 2) (‖z‖ ^ 2)) / (2 * Fintype.card ι : ℝ) := by
  have hq : ∀ i : ι, 0 < diagonalActivity (fun _ => 0) z i := by
    intro i
    simpa only [diagonalActivity, sub_zero] using sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [fockBrownMeasure_potential_eq_dyson _ _ _ z hq]
  have hAct : diagonalActivity (fun _ : ι => 0) z = fun _ => ‖z‖ ^ 2 := by
    funext i; simp only [diagonalActivity, sub_zero]
  simp only [hAct]
  rw [zeroHeightDysonPotential_diagonal _ (fun i => sq_nonneg (b i)) (sq_pos_of_pos (norm_pos_iff.mpr hz))]

theorem diagonal_fockBrown_eq_circular_mixture (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {B : ℝ} (hbB : ∀ i, b i ≤ B) :
    fockBrownMeasure (Matrix.diagonal (fun i => b i ^ 2))
      (diagonal_profile_nonneg _ (fun i => sq_nonneg (b i))) (fun _ => 0) = diagonalCircularMixture b := by
  apply ProbabilityMeasure.toMeasure_injective
  apply compact_measure_eq_of_ae_potential_eq _ _
    (fockBrownMeasure_ae_norm_le _ (diagonal_profile_nonneg _ (fun i => sq_nonneg (b i))) (fun _ => 0))
    (diagonalCircularMixture_ae_norm_le b hb hbB)
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  rw [diagonal_fockBrown_potential b z hz, diagonalCircularMixture_potential b hb z hz]

end EllipticLaw.Section5
