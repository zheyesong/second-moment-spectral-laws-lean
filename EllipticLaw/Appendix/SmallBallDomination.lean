module

public import EllipticLaw.Appendix.CoordinateProjectionSmallBall

/-! # Power small-ball estimates under pointwise norm domination -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasPowerSmallBall.all_positive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} {C a : ℝ}
    (h : HasPowerSmallBall μ f C a) (hC : 1 ≤ C) (ha : 0 ≤ a) :
    ∀ t : ℝ, 0 < t → μ {x | ‖f x‖ ≤ t} ≤ ENNReal.ofReal (C * t ^ a) := by
  intro t ht
  by_cases ht1 : t < 1
  · exact h t ht ht1
  · have hp : 1 ≤ t ^ a := Real.one_le_rpow (by linarith) ha
    calc
      μ {x | ‖f x‖ ≤ t} ≤ 1 := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        nlinarith

theorem HasPowerSmallBall.of_norm_domination {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ} {C a K : ℝ}
    (h : HasPowerSmallBall μ g C a) (hC : 1 ≤ C) (ha : 0 ≤ a) (hK : 0 < K)
    (hfg : ∀ x, ‖g x‖ ≤ K * ‖f x‖) :
    HasPowerSmallBall μ f (C * K ^ a) a := by
  intro t ht ht1
  calc
    μ {x | ‖f x‖ ≤ t} ≤ μ {x | ‖g x‖ ≤ K * t} := by
      apply measure_mono
      intro x hx
      exact (hfg x).trans (mul_le_mul_of_nonneg_left hx hK.le)
    _ ≤ ENNReal.ofReal (C * (K * t) ^ a) := h.all_positive hC ha _ (mul_pos hK ht)
    _ = _ := by rw [Real.mul_rpow hK.le ht.le]; congr 1; ring

end EllipticLaw
