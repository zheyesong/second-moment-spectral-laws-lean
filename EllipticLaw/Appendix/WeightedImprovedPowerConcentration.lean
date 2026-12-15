module

public import EllipticLaw.Appendix.WeightedGlobalCharacteristicBounds
public import EllipticLaw.Appendix.FourierPlateauConcentration
public import EllipticLaw.Appendix.WeightedPowerConcentration

/-! # A `3/8` concentration exponent from global block characteristic bounds -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exp_neg_inverse_square_le_cube {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Real.exp (-c * b⁻¹ ^ 2) ≤ (6 / c ^ 3) * b ^ 6 := by
  let x := c * b⁻¹ ^ 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hp := Real.pow_div_factorial_le_exp x hx.le 3
  norm_num at hp
  have hh := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < x ^ 3 / 6) hp
  have he : (x ^ 3 / 6)⁻¹ = 6 / c ^ 3 * b ^ 6 := by
    dsimp [x]
    field_simp
  rw [one_div, one_div, ← Real.exp_neg, he] at hh
  simpa only [x, neg_mul] using hh

theorem weighted_improved_concentration_from_characteristics {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
      (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ),
      (∑ i, (w i) ^ 2 = 1) →
      (∀ i a, HasPowerSmallBall μ (fun ω => (X i ω : ℂ) - a) C (2 / 5)) →
      (∀ i t, ‖charFun (μ.map (X i)) t‖ ≤ Real.exp (-c * min (t ^ 2) 1)) →
      ∀ a s : ℝ, 0 < s → s < 1 →
        μ.real {ω | |(∑ i, w i * X i ω) - a| ≤ s} ≤ A * s ^ (3 / 8 : ℝ) := by
  classical
  let L := Real.sqrt (Real.pi / c)
  let A := C + 2 * L + 24 / c ^ 3 + 1
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hA : 0 < A := by dsimp [A]; positivity
  have hCA : C ≤ A := by
    have hh : 0 ≤ 24 / c ^ 3 := by positivity
    dsimp [A]
    linarith
  have hKA : 2 * L + 24 / c ^ 3 ≤ A := by dsimp [A]; linarith
  refine ⟨A, hA, ?_⟩
  intro ι Ω _ _ μ _ X hX hi w hw hSB hgap a s hs hs1
  let b := s ^ (1 / 16 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hs _
  have hsb : s ≤ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
  have hsβ : s ≤ s ^ (3 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le
      (by norm_num : (3 / 8 : ℝ) ≤ 1)
  have hb6 : b ^ 6 = s ^ (3 / 8 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  have hquotPower : (s / b) ^ (2 / 5 : ℝ) = s ^ (3 / 8 : ℝ) := by
    rw [Real.div_rpow hs.le hb.le]
    change s ^ (2 / 5 : ℝ) / (s ^ (1 / 16 : ℝ)) ^ (2 / 5 : ℝ) = _
    rw [← Real.rpow_mul hs.le, ← Real.rpow_sub hs]
    norm_num
  have hF : Measurable (fun ω => ∑ i, w i * X i ω) := by fun_prop
  by_cases hmax : ∀ i, |w i| ≤ b
  · let ν := μ.map (fun ω => ∑ i, w i * X i ω)
    letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    have hchar : ∀ t : ℝ, ‖charFun ν t‖ ≤ Real.exp (-c * t ^ 2) + Real.exp (-c * b⁻¹ ^ 2) :=
      independent_weighted_global_char_bound μ X hX hi w hw hc.le hb hgap hmax
    have hh := shifted_concentration_of_gaussian_plateau_char_bound ν (inv_pos.mpr hs) hc hchar a
    rw [inv_inv] at hh
    have hmap : ν.real {x | |x - a| ≤ s} = μ.real {ω | |(∑ i, w i * X i ω) - a| ≤ s} := by
      exact map_measureReal_apply hF (by measurability)
    rw [hmap] at hh
    have he : 2 / s⁻¹ * Real.sqrt (Real.pi / c) = 2 * L * s := by dsimp [L]; field_simp
    rw [he] at hh
    have hp := exp_neg_inverse_square_le_cube hc hb
    rw [hb6] at hp
    have h1 := mul_le_mul_of_nonneg_left hsβ (show 0 ≤ 2 * L by positivity)
    have h2 := mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hs.le (3 / 8))
    apply hh.trans
    calc
      _ ≤ 2 * L * s ^ (3 / 8 : ℝ) + 4 * ((6 / c ^ 3) * s ^ (3 / 8 : ℝ)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hp (by norm_num))
      _ = (2 * L + 24 / c ^ 3) * s ^ (3 / 8 : ℝ) := by ring
      _ ≤ _ := h2
  · push Not at hmax
    obtain ⟨i, hiw⟩ := hmax
    have hwi : w i ≠ 0 := abs_pos.mp (hb.trans hiw)
    have hquot : 0 < s / |w i| := div_pos hs (abs_pos.mpr hwi)
    have hquotb : s / |w i| < s / b := div_lt_div_of_pos_left hs hb hiw
    have hquot1 : s / |w i| < 1 := (div_lt_one (abs_pos.mpr hwi)).mpr (hsb.trans_lt hiw)
    have hwInd : iIndepFun (fun j ω => w j * X j ω) μ :=
      hi.comp (fun j x => w j * x) (fun _ => by fun_prop)
    let Y : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.erase i, w j * X j ω
    have hY : Measurable Y := by dsimp [Y]; fun_prop
    have hind : IndepFun (fun ω => w i * X i ω) Y μ := by
      have h := (hwInd.indepFun_finsetSum_of_notMem (fun j => by fun_prop)
        (by simp : i ∉ Finset.univ.erase i)).symm
      have he : (∑ j ∈ Finset.univ.erase i, fun ω => w j * X j ω) = Y := by
        funext ω
        simp only [Finset.sum_apply, Y]
      rw [he] at h
      exact h
    have hh := independent_real_add_concentration μ (by fun_prop) hY hind
      (fun a => weighted_real_single_concentration μ hC hwi hs hquot1 (hSB i) a) a
    have hsum : ∀ ω, w i * X i ω + Y ω = ∑ j, w j * X j ω := by
      intro ω
      dsimp [Y]
      rw [add_comm]
      exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
    simp_rw [hsum] at hh
    have hp : μ.real {ω | |(∑ j, w j * X j ω) - a| ≤ s} ≤ C * (s / |w i|) ^ (2 / 5 : ℝ) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      simpa only [← measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ C * (s / |w i|) ^ (2 / 5 : ℝ))] using h
    have hqpow : (s / |w i|) ^ (2 / 5 : ℝ) ≤ s ^ (3 / 8 : ℝ) := by
      rw [← hquotPower]
      exact Real.rpow_le_rpow hquot.le hquotb.le (by norm_num)
    exact hp.trans ((mul_le_mul_of_nonneg_left hqpow hC).trans
      (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hs.le _)))

end EllipticLaw
