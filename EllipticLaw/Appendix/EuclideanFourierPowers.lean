module

public import EllipticLaw.Appendix.CharacteristicHighPowers
public import EllipticLaw.Appendix.CoordinateGlobalCharacteristicGap

/-! # Uniform high Fourier powers of Euclidean block projections -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinate_projection_high_power_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 →
      ∀ q : ℝ, 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ q) ∧
        (∫ t, ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ q) ≤ K / Real.sqrt q := by
  obtain ⟨c, hc, hgap⟩ := coordinate_global_characteristic_gap (D := D) hM
  obtain ⟨A, hA, hfourth⟩ := coordinate_projection_fourth_fourier_bound (D := D) hM
  obtain ⟨K, hK, hp⟩ := characteristic_high_power_integral_bound hc hA
  refine ⟨K, hK, ?_⟩
  intro n hn μ _ hD hi hm l hl q hq
  let ν := μ.map (realCoordinateForm l)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff ((show Measurable (realCoordinateForm l) by unfold realCoordinateForm; fun_prop).aemeasurable)).mpr inferInstance
  obtain ⟨hi4, hb4⟩ := hfourth hn μ hD hi hm l hl
  exact hp ν (hgap hn μ hD hi hm l hl) hi4 hb4 q hq

theorem euclidean_projection_high_power_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℕ}, 0 < d → d ≤ 4 →
      ∀ (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → MemLp (fun x : Coordinates d => x) 2 μ →
      (∫ x, ‖x‖ ^ 2 ∂μ) ≤ M →
      ∀ (l : Fin d → ℝ), realRowEnergy l = 1 →
      ∀ q : ℝ, 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (realCoordinateProjection l)) t‖ ^ q) ∧
        (∫ t, ‖charFun (μ.map (realCoordinateProjection l)) t‖ ^ q) ≤ K / Real.sqrt q := by
  obtain ⟨K, hK, hgap⟩ := coordinate_projection_high_power_bound (D := D) hM
  refine ⟨K, hK, ?_⟩
  intro d hd hd4 μ _ hD hMem hMoment l hl q hq
  cases d with
  | zero => omega
  | succ n =>
    let T : Coordinates (n + 1) → (Fin (n + 1) → ℝ) := WithLp.ofLp
    let ν := μ.map T
    have hT : Measurable T := (PiLp.volume_preserving_ofLp (Fin (n + 1))).measurable
    letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    have hDν : ν ≤ (D : ℝ≥0∞) • volume := by
      have hh := Measure.map_mono hD hT
      rw [Measure.map_smul _ hT.aemeasurable,
        (PiLp.volume_preserving_ofLp (Fin (n + 1))).map_eq] at hh
      exact hh
    have hsq : Measurable (realCoordinateSquareSum (n := n + 1)) := by
      unfold realCoordinateSquareSum
      fun_prop
    have he : (fun x : Coordinates (n + 1) => realCoordinateSquareSum (T x)) =
        (fun x => ‖x‖ ^ 2) := by
      funext x
      exact (EuclideanSpace.real_norm_sq_eq x).symm
    have hi : Integrable realCoordinateSquareSum ν := by
      apply (integrable_map_measure hsq.aestronglyMeasurable hT.aemeasurable).mpr
      simpa only [Function.comp_def, he] using memLp_norm_square_integrable hMem
    have hm : (∫ x, realCoordinateSquareSum x ∂ν) ≤ M := by
      rw [show ν = μ.map T from rfl, integral_map hT.aemeasurable hsq.aestronglyMeasurable]
      simpa only [he] using hMoment
    have hh := hgap (by omega) ν hDν hi hm l hl q hq
    have hmap : ν.map (realCoordinateForm l) = μ.map (realCoordinateProjection l) := by
      rw [show ν = μ.map T from rfl, Measure.map_map (by unfold realCoordinateForm; fun_prop) hT]
      rfl
    rwa [hmap] at hh

end EllipticLaw
