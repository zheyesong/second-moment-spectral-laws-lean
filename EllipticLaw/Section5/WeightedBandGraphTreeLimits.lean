module

public import EllipticLaw.Section5.BandGraphRootContinuity
public import EllipticLaw.Section5.UnitGridIntegral
public import EllipticLaw.Section5.AlmostEverywhereGridQuadrature

/-! # The power-integral limit for every literal finite graph tree -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem realRootedTreeSum_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (K : Profile ι)
    (hSym : ∀ i j, K i j = K j i) (r : V) :
    (∑ i, realRootedTreeSum G K hSym r i) = ∑ φ : V → ι, graphKernelLabelProduct G K hSym φ := by
  classical
  unfold realRootedTreeSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  simp

theorem weighted_band_graph_tree_power_integral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hTree : G.IsTree) (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x)
    (W : ℕ → ℕ) (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => treeWeight G (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_symmetric b n (W n))) atTop
      (nhds (∫ x in Ico (0 : ℝ) 1, b x ^ (2 * Nat.card G.edgeSet))) := by
  classical
  obtain ⟨r⟩ := hTree.connected.nonempty
  let μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let F : ℕ → ℝ → ℝ := fun n => unitGridStep n (fun i => realRootedTreeSum G
    (weightedPeriodicBandProfile b n (W n)) (weightedPeriodicBandProfile_symmetric b n (W n)) r i)
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (unitGridStep_measurable n _).aestronglyMeasurable
  have hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B ^ (2 * Nat.card G.edgeSet) := by
    filter_upwards [periodicBandKernel_eventually_stochastic W hSub] with n hn
    exact ae_of_all _ (fun x => by
      change ‖realRootedTreeSum G (weightedPeriodicBandProfile b n (W n))
        (weightedPeriodicBandProfile_symmetric b n (W n)) r (unitGridIndex n x)‖ ≤ _
      rw [Real.norm_eq_abs]
      exact weighted_root_sum_bound G hTree (periodicBandKernel n (W n))
        (periodicBandKernel_nonneg n (W n)) (periodicBandKernel_symmetric n (W n)) hn
        (sampledEnvelope b n) (fun i => hb _) hB (fun i => hbB _) r (unitGridIndex n x))
  have hLimit : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop
      (nhds (b x ^ (2 * Nat.card G.edgeSet))) := by
    have hNe : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [hCont, ae_restrict_mem measurableSet_Ico, hNe] with x hc hx hne
    exact band_graph_root_at_continuity G hTree r b W hSub ⟨lt_of_le_of_ne hx.1 hne.symm, hx.2⟩ hc
  have hInt := tendsto_integral_filter_of_norm_le_const (μ := μ) (F := F)
    (f := fun x => b x ^ (2 * Nat.card G.edgeSet))
    (Eventually.of_forall hMeas) ⟨B ^ (2 * Nat.card G.edgeSet), hBound⟩ hLimit
  have hEq (n : ℕ) : (∫ x, F n x ∂μ) = treeWeight G (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_symmetric b n (W n)) := by
    change (∫ x in Ico (0 : ℝ) 1, unitGridStep n _ x) = _
    rw [unitGridStep_integral, realRootedTreeSum_sum]
    simp only [treeWeight, graphKernelLabelProduct, graphEdgeProduct, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one]
  simpa only [hEq, μ] using hInt

end EllipticLaw.Section5
