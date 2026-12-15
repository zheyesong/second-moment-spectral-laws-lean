module

public import EllipticLaw.Section5.RootedEnvelopeError
public import EllipticLaw.Section5.BandSampleContinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Root-conditioned weighted tree sums converge at every interior continuity point -/

@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem band_graph_root_at_continuity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hTree : G.IsTree) (r : V) (b : ℝ → ℝ) (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hb : ContinuousAt b x) :
    Tendsto (fun n => realRootedTreeSum G (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_symmetric b n (W n)) r (unitGridIndex n x))
      atTop (nhds (b x ^ (2 * Nat.card G.edgeSet))) := by
  let D := Fintype.card V
  have hWindow : Tendsto (fun n => ((D * W n : ℕ) : ℝ) / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_mul, ← mul_div_assoc, mul_zero] using hSub.const_mul (D : ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp
    (graphEnvelopeProduct_continuous G).continuousAt (ε / 2) (by positivity)
  filter_upwards [band_sample_values_near_continuity b (fun n => D * W n) hWindow hx hb hδ,
    periodicBandKernel_eventually_stochastic W hSub] with n hn hRows
  have hErr : |realRootedTreeSum G (weightedPeriodicBandProfile b n (W n))
      (weightedPeriodicBandProfile_symmetric b n (W n)) r (unitGridIndex n x) -
        b x ^ (2 * Nat.card G.edgeSet)| ≤ ε / 2 := by
    apply weighted_root_sum_error G (periodicBandKernel n (W n)) (periodicBandKernel_nonneg n (W n))
      (periodicBandKernel_symmetric n (W n)) (sampledEnvelope b n) r (unitGridIndex n x)
      (real_stochastic_tree_root_sum G hTree _ (periodicBandKernel_symmetric n (W n)) hRows r _) (by positivity)
    intro φ hφ hPos
    have hAll : ∀ v : V, dist (sampledEnvelope b n (φ v)) (b x) < δ := by
      intro v
      apply hn (φ v)
      rw [← hφ]
      exact band_graph_positive_labels_local G hTree.connected φ hPos r v
    have hDist : dist (fun v : V => sampledEnvelope b n (φ v)) (fun _ : V => b x) < δ :=
      (dist_pi_lt_iff hδ).mpr hAll
    have h := hNear hDist
    simpa only [Real.dist_eq, graphEnvelopeProduct_const] using h.le
  rw [Real.dist_eq]
  exact hErr.trans_lt (by linarith)

end EllipticLaw.Section5
