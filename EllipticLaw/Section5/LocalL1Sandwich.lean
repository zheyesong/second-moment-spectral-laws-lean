module

public import EllipticLaw.Section5.LocalL1LimitBounds

/-! # An almost-everywhere sandwich passes a common local L1 limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem abs_sub_le_sum_of_sandwich {l p u g : ℝ} (hl : l ≤ p) (hu : p ≤ u) :
    |p - g| ≤ |l - g| + |u - g| := by
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (l - g), abs_nonneg (u - g)]
  · linarith [le_abs_self (u - g), abs_nonneg (l - g)]

theorem tendstoPlanarLocalL1_of_sandwich (l p u : ℕ → ℂ → ℝ) (g : ℂ → ℝ)
    (hl : ∀ n, PlanarLocallyIntegrable (l n)) (hp : ∀ n, PlanarLocallyIntegrable (p n))
    (hu : ∀ n, PlanarLocallyIntegrable (u n)) (hg : PlanarLocallyIntegrable g)
    (hSandwich : ∀ n, ∀ᵐ z ∂(volume : Measure ℂ), l n z ≤ p n z ∧ p n z ≤ u n z)
    (hlLim : TendstoPlanarLocalL1 l g) (huLim : TendstoPlanarLocalL1 u g) :
    TendstoPlanarLocalL1 p g := by
  intro R
  have hBound (n : ℕ) : planarLocalDistance (p n) g R ≤
      planarLocalDistance (l n) g R + planarLocalDistance (u n) g R := by
    have hPoint : ∀ᵐ z ∂((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) R)),
        |p n z - g z| ≤ |l n z - g z| + |u n z - g z| := by
      filter_upwards [ae_restrict_of_ae (hSandwich n)] with z hz
      exact abs_sub_le_sum_of_sandwich hz.1 hz.2
    have hi := integral_mono_ae ((hp n R).sub (hg R)).abs
      (((hl n R).sub (hg R)).abs.add ((hu n R).sub (hg R)).abs) hPoint
    have hAdd := integral_add ((hl n R).sub (hg R)).abs ((hu n R).sub (hg R)).abs
    simp only [Pi.add_apply, Pi.sub_apply] at hi hAdd
    exact hi.trans_eq hAdd
  apply squeeze_zero (fun n => planarLocalDistance_nonneg _ _ _) hBound
  simpa only [add_zero] using (hlLim R).add (huLim R)

end EllipticLaw.Section5
