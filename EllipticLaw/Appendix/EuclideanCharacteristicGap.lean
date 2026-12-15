module

public import EllipticLaw.Appendix.CoordinateGlobalCharacteristicGap

/-! # Global characteristic gaps in the actual Euclidean coordinate spaces -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem euclidean_projection_global_characteristic_gap {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℕ}, 0 < d → d ≤ 4 →
      ∀ (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → MemLp (fun x : Coordinates d => x) 2 μ →
      (∫ x, ‖x‖ ^ 2 ∂μ) ≤ M →
      ∀ (l : Fin d → ℝ), realRowEnergy l = 1 →
      ∀ t : ℝ, ‖charFun (μ.map (realCoordinateProjection l)) t‖ ≤
        Real.exp (-c * min (t ^ 2) 1) := by
  obtain ⟨c, hc, hgap⟩ := coordinate_global_characteristic_gap (D := D) hM
  refine ⟨c, hc, ?_⟩
  intro d hd hd4 μ _ hD hMem hMoment l hl t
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
    have hh := hgap (by omega) ν hDν hi hm l hl t
    have hmap : ν.map (realCoordinateForm l) = μ.map (realCoordinateProjection l) := by
      rw [show ν = μ.map T from rfl, Measure.map_map (by unfold realCoordinateForm; fun_prop) hT]
      rfl
    rwa [hmap] at hh

theorem euclidean_block_global_characteristic_gap {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}, 0 < d → d ≤ 4 →
      ∀ (X : Ω → Coordinates d), Measurable X →
      μ.map X ≤ (D : ℝ≥0∞) • volume → MemLp X 2 μ →
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ M →
      ∀ (l : Fin d → ℝ), realRowEnergy l = 1 →
      ∀ t : ℝ, ‖charFun (μ.map (fun ω => realCoordinateProjection l (X ω))) t‖ ≤
        Real.exp (-c * min (t ^ 2) 1) := by
  obtain ⟨c, hc, hgap⟩ := euclidean_projection_global_characteristic_gap (D := D) hM
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ d hd hd4 X hX hD hMem hMoment l hl t
  letI : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hi : MemLp (fun x : Coordinates d => x) 2 (μ.map X) :=
    (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).mpr hMem
  have hm : (∫ x : Coordinates d, ‖x‖ ^ 2 ∂(μ.map X)) ≤ M := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    exact hMoment
  have hh := hgap hd hd4 (μ.map X) hD hi hm l hl t
  rw [Measure.map_map (by unfold realCoordinateProjection; fun_prop) hX] at hh
  exact hh

end EllipticLaw
