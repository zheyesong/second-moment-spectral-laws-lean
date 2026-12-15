module

public import EllipticLaw.Section5.BandDiagonalBrownReduction

/-! # The explicit power-integral limit of weighted-band tree coefficients -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem weighted_band_unit_tree_reduction (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 1) -
      markedPlaneWeight t (Matrix.diagonal (fun i => sampledEnvelope b n i ^ 2)) (fun _ => 1))
      atTop (nhds 0) := by
  have hRows := periodicBandKernel_eventually_stochastic W hSub
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hBound : ∀ᶠ n in atTop,
      ‖markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 1) -
        markedPlaneWeight t (Matrix.diagonal (fun i => sampledEnvelope b n i ^ 2)) (fun _ => 1)‖ ≤
        planeTreeOscillationConstant B t * averageKernelOscillation
          (periodicBandKernel n (W n)) (sampledEnvelope b n) := by
    filter_upwards [hRows] with n hn
    exact (norm_markedPlaneWeight_difference t _ _ _).trans
      (weighted_plane_message_diagonal_error _ (periodicBandKernel_nonneg n (W n))
        (periodicBandKernel_symmetric n (W n)) hn _ hB (fun i => hb _) (fun i => hbB _) t)
  have hLim := (ae_continuous_band_average_oscillation b W
    (fun x _ => by rw [abs_of_nonneg (hb x)]; exact hbB x) hCont hSub).const_mul
      (planeTreeOscillationConstant B t)
  rw [mul_zero] at hLim
  exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) hBound hLim

theorem weighted_band_tree_power_integral (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 1))
      atTop (nhds ((∫ x in Ico (0 : ℝ) 1, b x ^ (2 * planeTreeEdgeCount t) : ℝ) : ℂ)) := by
  have hPowerCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)),
      ContinuousAt (fun x => b x ^ (2 * planeTreeEdgeCount t)) x :=
    hCont.mono (fun x hx => hx.pow _)
  have hPowerBound (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
      |b x ^ (2 * planeTreeEdgeCount t)| ≤ B ^ (2 * planeTreeEdgeCount t) := by
    rw [abs_of_nonneg (pow_nonneg (hb x) _)]
    exact pow_le_pow_left₀ (hb x) (hbB x) _
  have hQuad := (ae_continuous_grid_quadrature _ hPowerBound hPowerCont).2
  have hDiag : Tendsto (fun n => markedPlaneWeight t
      (Matrix.diagonal (fun i => sampledEnvelope b n i ^ 2)) (fun _ => 1)) atTop
      (nhds ((∫ x in Ico (0 : ℝ) 1, b x ^ (2 * planeTreeEdgeCount t) : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, weighted_plane_weight_diagonal_unit_value, sampledEnvelope,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp hQuad
  have h := (weighted_band_unit_tree_reduction b hb hB hbB hCont W hSub t).add hDiag
  simpa only [sub_add_cancel, zero_add] using h

theorem weighted_band_zero_mark_tree_power_integral (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    (t : MarkedPlaneTree) (ht : planeTreeFirstTotal t + planeTreeSecondTotal t = 0) :
    Tendsto (fun n => markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 0))
      atTop (nhds ((∫ x in Ico (0 : ℝ) 1, b x ^ (2 * planeTreeEdgeCount t) : ℝ) : ℂ)) := by
  have hEq (n : ℕ) : markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 0) =
      markedPlaneWeight t (weightedPeriodicBandProfile b n (W n)) (fun _ => 1) := by
    unfold markedPlaneWeight
    rw [markedPlaneMessage_zero_marks_field_independent _ t ht (fun _ => 0) (fun _ => 1)]
  simpa only [hEq] using weighted_band_tree_power_integral b hb hB hbB hCont W hSub t

end EllipticLaw.Section5
