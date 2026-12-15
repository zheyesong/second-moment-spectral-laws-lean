module

public import EllipticLaw.Appendix.CoordinateHighFrequencyGap
public import EllipticLaw.Appendix.UniformCharacteristicGap

/-! # A uniform characteristic-function gap at every frequency -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinate_global_characteristic_gap {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 →
      ∀ t : ℝ, ‖charFun (μ.map (realCoordinateForm l)) t‖ ≤
        Real.exp (-c * min (t ^ 2) 1) := by
  let C : ℝ := 32 * (D : ℝ) + M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨c0, T, hc0, hT, hlocal⟩ :=
    uniform_characteristic_gap_of_smallBall_secondMoment hC (by norm_num : (0 : ℝ) < 2 / 5) hM
  obtain ⟨c1, hc1, hhigh⟩ := coordinate_highFrequency_gap (D := D) hM hT
  refine ⟨min c0 c1, lt_min hc0 hc1, ?_⟩
  intro n hn μ _ hd hi hm l hl t
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  let ν := μ.map (realCoordinateForm l)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hpoint : ∀ x : Fin (n + 1) → ℝ, realCoordinateForm l x ^ 2 ≤ realCoordinateSquareSum x := by
    intro x
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ l x
    change realCoordinateForm l x ^ 2 ≤ realRowEnergy l * realCoordinateSquareSum x at hh
    rwa [hl, one_mul] at hh
  have hYi : Integrable (fun x => realCoordinateForm l x ^ 2) μ := by
    apply hi.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  have hνi : Integrable (fun y : ℝ => y ^ 2) ν :=
    (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hYi
  have hνm : (∫ y : ℝ, y ^ 2 ∂ν) ≤ M := by
    rw [show ν = μ.map (realCoordinateForm l) from rfl,
      integral_map hf.aemeasurable (by fun_prop)]
    exact (integral_mono hYi hi hpoint).trans hm
  have hSB : ∀ w : ℂ, HasPowerSmallBall ν (fun y => (y : ℂ) - w) C (2 / 5) := by
    intro w s hs hs1
    have hc : coefficientEnergy (fun i => (l i : ℂ)) = 1 := by
      rwa [← realRowEnergy_eq_complex]
    have hraw := (linear_projection_powerSmallBall hn μ hd hi _ hc w).mono_constant
      (show 32 * (D : ℝ) + (∫ x, realCoordinateSquareSum x ∂μ) ≤ C by dsimp [C]; linarith)
    have hco : (fun x : Fin (n + 1) → ℝ => coordinateLinearForm (fun i => (l i : ℂ)) x) =
        (fun x => (realCoordinateForm l x : ℂ)) := by
      funext x
      simp only [coordinateLinearForm, realCoordinateForm, Complex.ofReal_sum, Complex.ofReal_mul]
    change (μ.map (realCoordinateForm l)) {y | ‖(y : ℂ) - w‖ ≤ s} ≤ _
    rw [Measure.map_apply hf (by measurability)]
    simpa only [hco, Set.preimage_ofPred_eq] using! hraw s hs hs1
  by_cases ht : |t| ≤ T
  · have hh := hlocal ν hνi hνm hSB t ht
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul (min_le_left c0 c1) (min_le_left (t ^ 2) 1)
      (le_min (sq_nonneg _) zero_le_one) hc0.le
    linarith
  · have hh := hhigh hn μ hd hi hm l hl t (le_of_not_ge ht)
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hp := mul_le_mul_of_nonneg_left (min_le_right (t ^ 2) 1)
      (le_of_lt (lt_min hc0 hc1))
    nlinarith [min_le_right c0 c1]

end EllipticLaw
