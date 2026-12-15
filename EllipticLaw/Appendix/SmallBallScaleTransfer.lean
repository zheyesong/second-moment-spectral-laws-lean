module

public import EllipticLaw.Appendix.SmallBallDomination
public import EllipticLaw.Appendix.MixtureError

/-! # Appendix A.3: passing from the nonconstant scale B to the full scale M -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem norm_div_real_le_iff {M : ℝ} (hM : 0 < M) (z : ℂ) (t : ℝ) :
    ‖z / (M : ℂ)‖ ≤ t ↔ ‖z‖ ≤ t * M := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_le_iff₀ hM]

theorem smallBall_nonconstant_to_full_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) (c : ℂ)
    {B M C V a : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (_ha : 0 < a) (ha2 : a ≤ 2) (hscale : M ^ 2 = ‖c‖ ^ 2 + B ^ 2)
    (hi : Integrable (fun x => ‖f x - c‖ ^ 2) μ)
    (hvar : (∫ x, ‖f x - c‖ ^ 2 ∂μ) ≤ V * B ^ 2)
    (hSB : 0 < B → ∀ w : ℂ, HasPowerSmallBall μ (fun x => (f x - w) / (B : ℂ)) C a) :
    HasPowerSmallBall μ (fun x => f x / (M : ℂ)) (C + 4 * V + 4) (a / 2) := by
  intro t ht ht1
  change μ {x | ‖f x / (M : ℂ)‖ ≤ t} ≤ _
  let S := {x | ‖f x / (M : ℂ)‖ ≤ t}
  have hp : t ≤ t ^ (a / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith : a / 2 ≤ 1)
  have hpow : 0 ≤ t ^ (a / 2) := Real.rpow_nonneg ht.le _
  have hK : 0 ≤ C + 4 * V + 4 := by positivity
  by_cases htq : t < 1 / 4
  · by_cases hbig : Real.sqrt t * M ≤ B
    · have hBp : 0 < B := (mul_pos (Real.sqrt_pos.mpr ht) hM).trans_le hbig
      have hsub : S ⊆ {x | ‖f x / (B : ℂ)‖ ≤ Real.sqrt t} := by
        intro x hx
        apply (norm_div_real_le_iff hBp _ _).mpr
        have hx' := (norm_div_real_le_iff hM _ _).mp hx
        have hs : t * M ≤ Real.sqrt t * B := by
          have hh := mul_le_mul_of_nonneg_left hbig (Real.sqrt_nonneg t)
          nlinarith [Real.sq_sqrt ht.le]
        exact hx'.trans hs
      have hh := hSB hBp 0 (Real.sqrt t) (Real.sqrt_pos.mpr ht) (by nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t] : Real.sqrt t < 1)
      simp only [sub_zero] at hh
      have he : (Real.sqrt t) ^ a = t ^ (a / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
        congr 1
        ring
      rw [he] at hh
      exact (measure_mono hsub).trans (hh.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    · have hsmall : B < Real.sqrt t * M := lt_of_not_ge hbig
      have hBs : B ^ 2 < t * M ^ 2 := by
        have hh := pow_lt_pow_left₀ hsmall hB (show (2 : ℕ) ≠ 0 by decide)
        simpa only [mul_pow, Real.sq_sqrt ht.le] using hh
      have htM := mul_lt_mul_of_pos_right htq (sq_pos_of_pos hM)
      have hc : 3 * M / 4 ≤ ‖c‖ := by nlinarith [norm_nonneg c]
      have hsub : S ⊆ {x | M ^ 2 / 4 ≤ ‖f x - c‖ ^ 2} := by
        intro x hx
        have hx' := (norm_div_real_le_iff hM _ _).mp hx
        have htM' := mul_le_mul_of_nonneg_right htq.le hM.le
        have hd := norm_sub_norm_le c (f x)
        rw [norm_sub_rev c (f x)] at hd
        change M ^ 2 / 4 ≤ ‖f x - c‖ ^ 2
        nlinarith [norm_nonneg (f x - c)]
      have hmono := measureReal_mono (μ := μ) hsub
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ (fun x => sq_nonneg ‖f x - c‖)) hi (M ^ 2 / 4)
      have hmarkS : (M ^ 2 / 4) * μ.real S ≤ V * B ^ 2 :=
        (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hmark.trans hvar)
      have hreal : μ.real S ≤ 4 * V * t := by
        have hvB := mul_le_mul_of_nonneg_left hBs.le hV
        nlinarith [sq_pos_of_pos hM]
      have htotal : μ.real S ≤ (C + 4 * V + 4) * t ^ (a / 2) := by
        have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * V by positivity)
        nlinarith
      calc
        _ = ENNReal.ofReal (μ.real S) := (ofReal_measureReal).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal htotal
  · have hreal : μ.real S ≤ (C + 4 * V + 4) * t ^ (a / 2) := by
      have hprob : μ.real S ≤ 1 := measureReal_le_one
      have htq' : 1 / 4 ≤ t := le_of_not_gt htq
      nlinarith
    calc
      _ = ENNReal.ofReal (μ.real S) := (ofReal_measureReal).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end EllipticLaw
