module

public import EllipticLaw.Appendix.CharacteristicL1Concentration
public import EllipticLaw.Appendix.WeightedPowerConcentration

/-! # The exact two-fifths concentration exponent for independent weighted sums -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_exact_concentration_from_fourier_powers {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
      (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ),
      (∑ i, (w i) ^ 2 = 1) →
      (∀ i a, HasPowerSmallBall μ (fun ω => (X i ω : ℂ) - a) C (2 / 5)) →
      (∀ i (q : ℝ), 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (X i)) t‖ ^ q) ∧
        (∫ t, ‖charFun (μ.map (X i)) t‖ ^ q) ≤ K / Real.sqrt q) →
      ∀ a s : ℝ, 0 < s → s < 1 →
        μ.real {ω | |(∑ i, w i * X i ω) - a| ≤ s} ≤ A * s ^ (2 / 5 : ℝ) := by
  classical
  let B : ℝ := 2 ^ (2 / 5 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let A := C * B + 2 * K + B + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hCA : C * B ≤ A := by dsimp [A]; linarith
  have hKA : 2 * K ≤ A := by dsimp [A]; nlinarith [mul_nonneg hC hB.le]
  have hBA : B ≤ A := by dsimp [A]; nlinarith [mul_nonneg hC hB.le]
  refine ⟨A, hA, ?_⟩
  intro ι Ω _ _ μ _ X hX hi w hw hSB hPowers a s hs hs1
  have hsβ : s ≤ s ^ (2 / 5 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le
      (by norm_num : (2 / 5 : ℝ) ≤ 1)
  by_cases hsHalf : s < 1 / 2
  · by_cases hmax : ∀ i, |w i| ≤ 1 / 2
    · let F : Ω → ℝ := fun ω => ∑ i, w i * X i ω
      have hF : Measurable F := by dsimp [F]; fun_prop
      let ν := μ.map F
      letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
      obtain ⟨hiν, hbν⟩ := independent_weighted_char_integrable_of_small_weights μ X hX hi w hw hmax hK.le hPowers
      have hh := shifted_concentration_of_characteristic_l1_bound ν (inv_pos.mpr hs) hiν hbν a
      rw [inv_inv, map_measureReal_apply hF (by measurability)] at hh
      have he : 2 / s⁻¹ * K = 2 * K * s := by field_simp
      rw [he] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left hsβ (by positivity : 0 ≤ 2 * K)).trans
        (mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hs.le _)))
    · push Not at hmax
      obtain ⟨i, hiw⟩ := hmax
      have hwi : w i ≠ 0 := abs_pos.mp (lt_trans (by norm_num : (0 : ℝ) < 1/2) hiw)
      have hquot : 0 < s / |w i| := div_pos hs (abs_pos.mpr hwi)
      have hquot1 : s / |w i| < 1 := (div_lt_one (abs_pos.mpr hwi)).mpr (hsHalf.trans hiw)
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
      have hqpow : (s / |w i|) ^ (2 / 5 : ℝ) ≤ B * s ^ (2 / 5 : ℝ) := by
        have hq : s / |w i| ≤ 2 * s := by
          apply (div_le_iff₀ (abs_pos.mpr hwi)).mpr
          nlinarith
        calc
          _ ≤ (2 * s) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow hquot.le hq (by norm_num)
          _ = B * s ^ (2 / 5 : ℝ) := Real.mul_rpow (by norm_num) hs.le
      calc
        _ ≤ C * (s / |w i|) ^ (2 / 5 : ℝ) := hp
        _ ≤ C * (B * s ^ (2 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hqpow hC
        _ = (C * B) * s ^ (2 / 5 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hs.le _)
  · have hsH : (1 / 2 : ℝ) ≤ s := le_of_not_gt hsHalf
    have hpow : 1 ≤ B * s ^ (2 / 5 : ℝ) := by
      calc
        1 = (2 * (1 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by norm_num
        _ ≤ (2 * s) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        _ = B * s ^ (2 / 5 : ℝ) := Real.mul_rpow (by norm_num) hs.le
    have hprob : μ.real {ω | |(∑ i, w i * X i ω) - a| ≤ s} ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ _)
    exact hprob.trans (hpow.trans
      (mul_le_mul_of_nonneg_right hBA (Real.rpow_nonneg hs.le _)))

end EllipticLaw
