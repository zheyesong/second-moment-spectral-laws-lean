module

public import EllipticLaw.Section4.PressureTailBound

/-! # Pressure tails from logarithmic row tails and a bounded diagonal second moment -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def UniformPressureTails (S : GeneralProfileSequence) (a : (n : ℕ) → Fin (n + 1) → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop,
    ∀ᵐ z ∂(volume : Measure ℂ), R ≤ ‖z‖ → permanentPressure (S.S n) (a n) z ≤ Real.log ‖z‖ + η

theorem uniformPressureTails_of_row_tails (S : GeneralProfileSequence)
    (hTail : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n)))) : UniformPressureTails S a := by
  obtain ⟨A, hAb⟩ := hA
  let C := max A 0
  have hC : 0 ≤ C := le_max_right _ _
  have hAC (n : ℕ) : diagonalMeanSquare (a n) ≤ C := (hAb (Set.mem_range_self n)).trans (le_max_left _ _)
  intro η hη
  let M := (1 + (1 + η⁻¹) * C) / (2 * (1 + η))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨R₀, hR₀, hRows⟩ := hTail (η / 4) (by linarith)
  let R := max R₀ (4 * M / η + 1)
  have hRR₀ : R₀ ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := hR₀.trans hRR₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR₁
  have hRatio : 4 * M / η < R := by
    have hh := le_max_right R₀ (4 * M / η + 1)
    change 4 * M / η + 1 ≤ R at hh
    linarith
  have hCost : M / R ^ 2 < η / 4 := by
    have hh := (div_lt_iff₀ hη).mp hRatio
    have hsq : R ≤ R ^ 2 := by nlinarith
    have hMul := mul_le_mul_of_nonneg_left hsq hη.le
    apply (div_lt_iff₀ (sq_pos_of_pos hR)).mpr
    nlinarith
  refine ⟨R, hR₁, ?_⟩
  filter_upwards [hRows R hRR₀] with n hn
  apply ae_of_all
  intro z hz
  have hnz : 0 < ‖z‖ := hR.trans_le hz
  have hPoint := permanentPressure_tail_bound (S.S n) (a n) (S.nonneg n) hη (norm_pos_iff.mp hnz)
  have hRow := (averageLogRows_antitone_radius (S.S n) (S.nonneg n) hR hz).trans hn
  have hMoment : (1 + (1 + η⁻¹) * diagonalMeanSquare (a n)) / (2 * (1 + η) * ‖z‖ ^ 2) ≤ M / R ^ 2 := by
    calc
      _ ≤ (1 + (1 + η⁻¹) * C) / (2 * (1 + η) * ‖z‖ ^ 2) :=
        div_le_div_of_nonneg_right (add_le_add (le_refl 1)
          (mul_le_mul_of_nonneg_left (hAC n) (by positivity))) (by positivity)
      _ = M / ‖z‖ ^ 2 := by dsimp [M]; field_simp <;> ring
      _ ≤ M / R ^ 2 := div_le_div_of_nonneg_left hM (sq_pos_of_pos hR) (pow_le_pow_left₀ hR.le hz 2)
  have hLog : Real.log (1 + η) ≤ η := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + η by positivity)
    linarith
  linarith

theorem uniformPressureTails_of_vanishing_rescaling (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hTail : UniformPressureTails (S.rescale r c) a)
    (hCost : Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0)) : UniformPressureTails S a := by
  intro η hη
  obtain ⟨R, hR, hN⟩ := hTail (η / 2) (by linarith)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hN, hCost.eventually (eventually_lt_nhds hη)] with n hn hcn
  filter_upwards [hn, ae_diagonalActivity_pos (a n)] with z hz hq
  intro hzn
  have hne (i : Fin (n + 1)) : z ≠ a n i := by
    intro he
    have hi := hq i
    simp only [diagonalActivity, he, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hi
    linarith
  have hh := (permanentPressure_rescaling_bounds (S.S n) (S.nonneg n) (a n) hne
    (r n) (c n) (hr n) (hc n)).2
  have hp := hz hzn
  change permanentPressure (rescaleProfile (S.S n) (r n) (c n)) (a n) z ≤ Real.log ‖z‖ + η / 2 at hp
  linarith

end EllipticLaw.Section4
