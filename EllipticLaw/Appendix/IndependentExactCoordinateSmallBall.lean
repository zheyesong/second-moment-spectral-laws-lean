module

public import EllipticLaw.Appendix.IndependentExactBlockPower
public import EllipticLaw.Appendix.EuclideanFourierPowers
public import EllipticLaw.Appendix.ComplexBlockProjection

/-! # Exact two-fifths dimension-uniform concentration for independent support coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_coordinate_exactPowerSmallBall {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖ ^ 2 ∂(ν i)) ≤ M) →
      ∀ (a : (i : ι) → Fin (d i) → ℂ), (∑ i, coefficientEnergy (a i)) = 1 → ∀ z : ℂ,
        HasPowerSmallBall (Measure.pi ν)
          (fun x => (∑ i, coordinateLinearForm (a i) (fun j => x i j)) - z) A (2 / 5) := by
  have hC : 0 ≤ 32 * (D : ℝ) + M := by positivity
  obtain ⟨K, hK, hGlobal⟩ := euclidean_projection_high_power_bound (D := D) hM
  obtain ⟨A, hA, hReal⟩ := independent_real_block_exactPowerSmallBall hC hK
  refine ⟨max A 1 * 2 ^ (2 / 5 : ℝ), by positivity, ?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment a ha z
  have hProj : ∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ b : ℂ,
      HasPowerSmallBall (Measure.pi ν)
        (fun x => (realCoordinateProjection l (x i) : ℂ) - b) (32 * (D : ℝ) + M) (2 / 5) := by
    intro i l hl b
    have he : coefficientEnergy (fun j => (l j : ℂ)) = 1 := by
      rw [← realRowEnergy_eq_complex]
      exact hl
    have hh := (coordinate_projection_powerSmallBall (hd i) (hd4 i) (ν i) (hD i) (hMem i)
      (fun j => (l j : ℂ)) he b).mono_constant (B := 32 * (D : ℝ) + M) (by linarith [hMoment i])
    have hf : Measurable (fun x : Coordinates (d i) => coordinateLinearForm
        (fun j => (l j : ℂ)) (fun j => x j) - b) := by unfold coordinateLinearForm; fun_prop
    have hp := hh.comp_measurePreserving hf (measurePreserving_eval ν i)
    simpa only [← realCoordinateProjection_complex, Function.comp_def] using hp
  have hGap : ∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ q : ℝ, 4 ≤ q →
      Integrable (fun t => ‖charFun ((Measure.pi ν).map (fun x => realCoordinateProjection l (x i))) t‖ ^ q) ∧
        (∫ t, ‖charFun ((Measure.pi ν).map (fun x => realCoordinateProjection l (x i))) t‖ ^ q) ≤ K / Real.sqrt q := by
    intro i l hl q hq
    have hh := hGlobal (hd i) (hd4 i) (ν i) (hD i) (hMem i) (hMoment i) l hl q hq
    have he : (Measure.pi ν).map (fun x => realCoordinateProjection l (x i)) =
        (ν i).map (realCoordinateProjection l) := by
      have hp : Measurable (realCoordinateProjection l) := by unfold realCoordinateProjection; fun_prop
      have hm := congrArg (fun η : Measure (Coordinates (d i)) => η.map (realCoordinateProjection l))
        (measurePreserving_eval ν i).map_eq
      rw [Measure.map_map hp (measurable_pi_apply i)] at hm
      exact hm
    rwa [he]
  have hR := hReal (Measure.pi ν) d hd (fun i x => x i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)) hProj hGap
  exact complex_block_smallBall_of_real_block (Measure.pi ν) d (fun i x => x i)
    (by norm_num) hR a ha z

end EllipticLaw
