module

public import EllipticLaw.Appendix.ExponentialTailIntegral

/-! # Appendix A.4: explicit power small-ball hypotheses and qualitative nonvanishing -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- A normalized power small-ball estimate. This is a hypothesis, not an asserted result for stars. -/
def HasPowerSmallBall {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ) (C a : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → μ {x | ‖f x‖ ≤ t} ≤ ENNReal.ofReal (C * t ^ a)

theorem HasPowerSmallBall.zeroSet_null {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a : ℝ} (h : HasPowerSmallBall μ f C a) (ha : 0 < a) :
    μ {x | f x = 0} = 0 := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h0
  have hp := (ht.rpow_const_nhds_zero ha).const_mul C
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * ((1 : ℝ) / ((n : ℝ) + 2)) ^ a)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using! ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
  have hle : μ {x | f x = 0} ≤ 0 := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have hden : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg n (α := ℝ)]
    calc
      μ {x | f x = 0} ≤ μ {x | ‖f x‖ ≤ (1 : ℝ) / ((n : ℝ) + 2)} := by
        apply measure_mono
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [hx, norm_zero]
        positivity
      _ ≤ _ := h _ (by positivity) ((div_lt_one (by positivity)).mpr hden)
  exact nonpos_iff_eq_zero.mp hle

theorem HasPowerSmallBall.ae_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a : ℝ} (h : HasPowerSmallBall μ f C a) (ha : 0 < a) :
    ∀ᵐ x ∂μ, f x ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_not] using h.zeroSet_null ha

end EllipticLaw
