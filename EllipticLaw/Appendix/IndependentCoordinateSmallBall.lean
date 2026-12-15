module

public import EllipticLaw.Appendix.IndependentRealBlockPower
public import EllipticLaw.Appendix.ComplexBlockProjection

/-! # Dimension-uniform linear concentration for actual independent support coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_coordinate_powerSmallBall {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (d : ι → ℕ),
      (∀ i, 0 < d i) → (∀ i, d i ≤ 4) →
      ∀ (ν : (i : ι) → Measure (Coordinates (d i))) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≤ (D : ℝ≥0∞) • volume) →
      (∀ i, MemLp (fun x : Coordinates (d i) => x) 2 (ν i)) →
      (∀ i, (∫ x : Coordinates (d i), ‖x‖^2 ∂(ν i)) ≤ M) →
      ∀ (a : (i : ι) → Fin (d i) → ℂ), (∑ i, coefficientEnergy (a i)) = 1 → ∀ z : ℂ,
        HasPowerSmallBall (Measure.pi ν)
          (fun x => (∑ i, coordinateLinearForm (a i) (fun j => x i j))-z) A (2/7) := by
  have hC : 0 ≤ 32*(D:ℝ)+M := by positivity
  obtain ⟨A,hA,hReal⟩ := independent_real_block_powerSmallBall_general (α := 2/5) hC hM (by norm_num)
  norm_num only [show ((2/5:ℝ)/(1+2/5)) = 2/7 by norm_num] at hReal
  refine ⟨max A 1 * 2^(2/7:ℝ),by positivity,?_⟩
  intro ι _ d hd hd4 ν _ hD hMem hMoment a ha z
  have hXi : ∀ i, Integrable (fun x : (i : ι) → Coordinates (d i) => ‖x i‖^2) (Measure.pi ν) := by
    intro i
    exact (measurePreserving_eval ν i).integrable_comp_of_integrable
      (memLp_norm_square_integrable (hMem i))
  have hXm : ∀ i, (∫ x : (i : ι) → Coordinates (d i), ‖x i‖^2 ∂(Measure.pi ν)) ≤ M := by
    intro i
    have hh := hMoment i
    rw [← (measurePreserving_eval ν i).map_eq,integral_map
      (measurable_pi_apply i).aemeasurable (by fun_prop)] at hh
    exact hh
  have hProj : ∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ b : ℂ,
      HasPowerSmallBall (Measure.pi ν)
        (fun x => (realCoordinateProjection l (x i) : ℂ)-b) (32*(D:ℝ)+M) (2/5) := by
    intro i l hl b
    have he : coefficientEnergy (fun j => (l j : ℂ)) = 1 := by
      rw [← realRowEnergy_eq_complex]
      exact hl
    have hh := (coordinate_projection_powerSmallBall (hd i) (hd4 i) (ν i) (hD i) (hMem i)
      (fun j => (l j : ℂ)) he b).mono_constant (B := 32*(D:ℝ)+M) (by linarith [hMoment i])
    have hf : Measurable (fun x : Coordinates (d i) => coordinateLinearForm
        (fun j => (l j : ℂ)) (fun j => x j)-b) := by unfold coordinateLinearForm; fun_prop
    have hp := hh.comp_measurePreserving hf (measurePreserving_eval ν i)
    simpa only [← realCoordinateProjection_complex,Function.comp_def] using hp
  have hR := hReal (Measure.pi ν) d hd (fun i x => x i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)) hXi hXm hProj
  exact complex_block_smallBall_of_real_block (Measure.pi ν) d (fun i x => x i)
    (by norm_num) hR a ha z

end EllipticLaw
