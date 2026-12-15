module

public import EllipticLaw.Section4.DiskPressureTails

/-! # Uniformly small disk-average pressure excess under the paper's tail bounds -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def UniformPressureQuadraticUpper (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ᵐ z ∂(volume : Measure ℂ), permanentPressure (S.S n) (a n) z ≤ K + ‖z‖ ^ 2

theorem uniformPressureQuadraticUpper_of_row_tails (S : GeneralProfileSequence)
    (hTail : HasLogarithmicRowTails S) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n)))) : UniformPressureQuadraticUpper S a := by
  obtain ⟨K, hK, hBound⟩ := uniform_permanent_pressure_quadratic_upper S
    (row_tails_imply_bounded_log_row_average S hTail) a hA
  exact ⟨K, hK, fun n => ae_of_all _ (hBound n)⟩

theorem permanentPressure_rescaling_le_ae {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    ∀ᵐ z ∂(volume : Measure ℂ), permanentPressure S a z ≤
      permanentPressure (rescaleProfile S r c) a z + rescalingCost r c / 2 := by
  filter_upwards [ae_diagonalActivity_pos a] with z hq
  have hne (i : ι) : z ≠ a i := by
    intro he
    have hi := hq i
    simp only [diagonalActivity, he, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hi
    linarith
  have hh := (permanentPressure_rescaling_bounds S hS a hne r c hr hc).2
  linarith

theorem uniformPressureQuadraticUpper_of_bounded_rescaling (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hUpper : UniformPressureQuadraticUpper (S.rescale r c) a)
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n)))) : UniformPressureQuadraticUpper S a := by
  obtain ⟨K, hK, hBound⟩ := hUpper
  obtain ⟨B, hB⟩ := hCost
  refine ⟨K + max B 0 / 2, by positivity, ?_⟩
  intro n
  filter_upwards [hBound n, permanentPressure_rescaling_le_ae (S.S n) (S.nonneg n) (a n)
    (r n) (c n) (hr n) (hc n)] with z hz hres
  have hb := (hB (Set.mem_range_self n)).trans (le_max_left B 0)
  change permanentPressure (rescaleProfile (S.S n) (r n) (c n)) (a n) z ≤ K + ‖z‖ ^ 2 at hz
  linarith

theorem uniform_disk_pressure_excess_small (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hUpper : UniformPressureQuadraticUpper S a)
    (hTail : UniformPressureTails S a) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop,
      diskAverage R (permanentPressure (S.S n) (a n)) 0 - diskLogBaseline R < η := by
  obtain ⟨K, hK, hBound⟩ := hUpper
  intro η hη
  obtain ⟨T, hT, hN⟩ := hTail (η / 2) (by linarith)
  let C := pressureInnerCost K T / Real.pi
  have hC : 0 ≤ C := div_nonneg (pressureInnerCost_nonneg K T) Real.pi_pos.le
  let R := 4 * C / η + 1
  have hR₁ : 1 ≤ R := by
    have hh : 0 ≤ 4 * C / η := by positivity
    dsimp only [R]
    linarith
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR₁
  have hRatio : 4 * C / η < R := by dsimp [R]; linarith
  have hCost : pressureInnerCost K T / (Real.pi * R ^ 2) < η / 4 := by
    have hh := (div_lt_iff₀ hη).mp hRatio
    have hsq : R ≤ R ^ 2 := by nlinarith
    have hMul := mul_le_mul_of_nonneg_left hsq hη.le
    have hb : C / R ^ 2 < η / 4 := (div_lt_iff₀ (sq_pos_of_pos hR)).mpr (by nlinarith)
    convert hb using 1
    dsimp [C]
    ring
  refine ⟨R, hR₁, ?_⟩
  filter_upwards [hN] with n hn
  have hh := disk_average_tail_excess_bound (permanentPressure (S.S n) (a n))
    (show 0 ≤ η / 2 by positivity) hR
    (permanentPressure_integrableOn_ball (S.S n) (a n) (S.nonneg n) R) (hBound n) hn
  linarith

end EllipticLaw.Section4
