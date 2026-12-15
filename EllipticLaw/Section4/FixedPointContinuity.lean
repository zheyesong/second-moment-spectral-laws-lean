module

public import EllipticLaw.Section4.PositiveDysonUniqueness

/-! # Continuity from a contracting fixed-point residual -/

@[expose] public section
noncomputable section
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem tendsto_fixed_points_of_residual {α X : Type*} [MetricSpace X] {l : Filter α}
    (F : α → X → X) (x : α → X) (x₀ : X) (k : α → ℝ) {k₀ : ℝ}
    (hk₀ : k₀ < 1) (hk : Tendsto k l (nhds k₀))
    (hres : Tendsto (fun p => dist (F p x₀) x₀) l (nhds 0))
    (hfixed : ∀ᶠ p in l, F p (x p) = x p)
    (hcontract : ∀ᶠ p in l, dist (F p (x p)) (F p x₀) ≤ k p * dist (x p) x₀) :
    Tendsto x l (nhds x₀) := by
  have hden : 1 - k₀ ≠ 0 := (sub_pos.mpr hk₀).ne'
  have hlim : Tendsto (fun p => dist (F p x₀) x₀ / (1 - k p)) l (nhds 0) := by
    have hh := hres.div (tendsto_const_nhds.sub hk) hden
    change Tendsto (fun p => dist (F p x₀) x₀ / (1 - k p)) l (nhds (0 / (1 - k₀))) at hh
    simpa only [zero_div] using hh
  have hevent : ∀ᶠ p in l, k p < 1 := hk.eventually (gt_mem_nhds hk₀)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [hfixed, hcontract, hevent] with p hp hc hk'
  have htri := dist_triangle (F p (x p)) (F p x₀) x₀
  rw [hp] at htri hc
  apply (le_div_iff₀ (sub_pos.mpr hk')).mpr
  nlinarith

end EllipticLaw.Section4
