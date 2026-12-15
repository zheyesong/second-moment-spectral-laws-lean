module

public import EllipticLaw.Appendix.LocalMGFFourthMoment

/-! # The exact dimension scaling of the concentration bounds in (3.9) -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bernstein_dimension_bounds (A b : ℝ) (hA : 0 < A) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (_hY : Measurable Y)
      (N : ℝ), 1 ≤ N →
      (∀ t : ℝ, |t| ≤ b → Integrable (fun x => Real.exp (t * Y x)) μ ∧
        mgf Y μ t ≤ Real.exp ((A * N) * t ^ 2)) →
      (∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ |Y x|} ≤
        2 * Real.exp (-c * min (s ^ 2 / N) s)) ∧
      Integrable (fun x => Y x ^ 4) μ ∧ (∫ x, Y x ^ 4 ∂μ) ≤ C * N ^ 2 := by
  let c : ℝ := min (1 / (4 * A)) (b / 2)
  let C : ℝ := 48 * Real.exp 1 * (A + b⁻¹ ^ 2) ^ 2
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω _ μ _ Y hY N hN hmgf
  have hN0 : 0 < N := by linarith
  have hv : 0 < A * N := mul_pos hA hN0
  constructor
  · intro s hs
    have hh := bernstein_two_sided_tail_of_local_mgf μ hv hb hmgf hs
    have hrate : c * min (s ^ 2 / N) s ≤ min (s ^ 2 / (4 * (A * N))) (b * s / 2) := by
      have hquad : c * min (s ^ 2 / N) s ≤ (1 / (4 * A)) * (s ^ 2 / N) := by
        exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (by positivity) (by positivity)
      have hlin : c * min (s ^ 2 / N) s ≤ (b / 2) * s :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (by positivity) hs) (by positivity)
      apply le_min
      · convert hquad using 1
        ring
      · convert hlin using 1
        ring
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hrate])) (by norm_num))
  · have hh := fourthMoment_bound_of_local_mgf μ hY hv.le hb hmgf
    refine ⟨hh.1, hh.2.trans ?_⟩
    have hscale : A * N + b⁻¹ ^ 2 ≤ (A + b⁻¹ ^ 2) * N := by
      have hn := mul_le_mul_of_nonneg_left hN (sq_nonneg (b⁻¹))
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ A * N + b⁻¹ ^ 2) hscale 2
    have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 48 * Real.exp 1 by positivity)
    convert hm using 1
    dsimp only [C]
    ring

end EllipticLaw
