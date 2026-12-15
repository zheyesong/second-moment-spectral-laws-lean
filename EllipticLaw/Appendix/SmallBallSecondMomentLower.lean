module

public import EllipticLaw.Appendix.SmallBallScaleTransfer

/-! # A uniform power small-ball bound forces a uniform second-moment lower bound -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem powerSmallBall_secondMoment_lower_constant {C a : ℝ} (hC : 1 ≤ C) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) {M : ℝ}, 0 < M →
      Integrable (fun x => ‖f x‖^2) μ →
      HasPowerSmallBall μ (fun x => f x/(M:ℂ)) C a →
      M^2 ≤ K*(∫ x, ‖f x‖^2 ∂μ) := by
  have hCp : 0 < C := by linarith
  let t := (1/(2*C))^(1/a)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have htPow : t^a = 1/(2*C) := by
    dsimp [t]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/(2*C))]
    have hh : (1/a)*a = 1 := by field_simp
    rw [hh,Real.rpow_one]
  have hCt : C*t^a = 1/2 := by rw [htPow]; field_simp
  refine ⟨2/t^2,by positivity,?_⟩
  intro Ω _ μ _ f M hM hi hSB
  let S := {x | ‖f x/(M:ℂ)‖ ≤ t}
  let T := {x | t^2*M^2 ≤ ‖f x‖^2}
  have hS : μ.real S ≤ 1/2 := by
    have hh := hSB.all_positive hC ha.le t ht
    rw [hCt] at hh
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [← measureReal_def,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] using hr
  have hCover : Set.univ ⊆ S ∪ T := by
    intro x _
    by_cases hx : ‖f x/(M:ℂ)‖ ≤ t
    · exact Or.inl hx
    · apply Or.inr
      have hn : t*M < ‖f x‖ := by
        have hh : ¬ ‖f x‖ ≤ t*M := by simpa only [← norm_div_real_le_iff hM] using hx
        exact lt_of_not_ge hh
      change t^2*M^2 ≤ ‖f x‖^2
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg ht.le hM.le) hn.le 2
  have hT : 1/2 ≤ μ.real T := by
    have hh := (measureReal_mono (μ := μ) hCover).trans (measureReal_union_le S T)
    rw [probReal_univ] at hh
    linarith
  have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x => sq_nonneg ‖f x‖)) hi (t^2*M^2)
  have hMul := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t^2*M^2)
  have hBound : t^2*M^2 ≤ 2*(∫ x, ‖f x‖^2 ∂μ) := by
    change (t^2*M^2)*μ.real T ≤ _ at hMark
    nlinarith
  calc
    M^2 = (t^2*M^2)/t^2 := by field_simp
    _ ≤ (2*(∫ x, ‖f x‖^2 ∂μ))/t^2 := div_le_div_of_nonneg_right hBound (sq_nonneg t)
    _ = (2/t^2)*(∫ x, ‖f x‖^2 ∂μ) := by ring

end EllipticLaw
