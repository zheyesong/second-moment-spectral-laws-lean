module

public import EllipticLaw.Section5.AlmostEverywhereGridQuadrature
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Vanishing Darboux brackets imply almost-everywhere continuity -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem continuousAt_of_darboux_brackets (f : ℝ → ℝ) (l u : ℕ → ℝ → ℝ) {x : ℝ}
    (hl : ∀ n, ContinuousAt (l n) x) (hu : ∀ n, ContinuousAt (u n) x)
    (hBounds : ∀ n, ∀ᶠ y in nhds x, l n y ≤ f y ∧ f y ≤ u n y)
    (hGap : Tendsto (fun n => u n x - l n x) atTop (nhds 0)) : ContinuousAt f x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (hGap.eventually (eventually_lt_nhds (sub_pos.mpr ha))).exists
    obtain ⟨hxL, hxU⟩ := mem_of_mem_nhds (hBounds n)
    have hla : a < l n x := by linarith
    filter_upwards [(hl n).tendsto.eventually (eventually_gt_nhds hla), hBounds n] with y hy hb
    exact hy.trans_le hb.1
  · intro a ha
    obtain ⟨n, hn⟩ := (hGap.eventually (eventually_lt_nhds (sub_pos.mpr ha))).exists
    obtain ⟨hxL, hxU⟩ := mem_of_mem_nhds (hBounds n)
    have hua : u n x < a := by linarith
    filter_upwards [(hu n).tendsto.eventually (eventually_lt_nhds hua), hBounds n] with y hy hb
    exact hb.2.trans_lt hy

theorem nonneg_integral_zero_tendstoInMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g : ℕ → ℝ → ℝ) (hNonneg : ∀ n x, 0 ≤ g n x) (hInt : ∀ n, Integrable (g n) μ)
    (hMean : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (nhds 0)) :
    TendstoInMeasure μ g atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  have hDist (n : ℕ) : {x | ε ≤ dist (g n x) 0} = {x | ε ≤ g n x} := by
    ext x
    change (ε ≤ dist (g n x) 0) ↔ ε ≤ g n x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg n x)]
  simp only [hDist]
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    (by simpa only [zero_div] using hMean.div_const ε)
  apply (le_div_iff₀ hε).mpr
  simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hNonneg n)) (hInt n) ε

theorem ae_continuous_of_darboux_brackets {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (l u : ℕ → ℝ → ℝ)
    (hNonneg : ∀ n x, l n x ≤ u n x)
    (hInt : ∀ n, Integrable (fun x => u n x - l n x) μ)
    (hMean : Tendsto (fun n => ∫ x, u n x - l n x ∂μ) atTop (nhds 0))
    (hCont : ∀ᵐ x ∂μ, ∀ n, ContinuousAt (l n) x ∧ ContinuousAt (u n) x)
    (hBounds : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ y in nhds x, l n y ≤ f y ∧ f y ≤ u n y) :
    ∀ᵐ x ∂μ, ContinuousAt f x := by
  obtain ⟨k, _, hk⟩ := (nonneg_integral_zero_tendstoInMeasure (fun n x => u n x - l n x)
    (fun n x => sub_nonneg.mpr (hNonneg n x)) hInt hMean).exists_seq_tendsto_ae
  filter_upwards [hCont, hBounds, hk] with x hc hb hx
  exact continuousAt_of_darboux_brackets f (fun n => l (k n)) (fun n => u (k n))
    (fun n => (hc (k n)).1) (fun n => (hc (k n)).2) (fun n => hb (k n)) hx

end EllipticLaw.Section5
