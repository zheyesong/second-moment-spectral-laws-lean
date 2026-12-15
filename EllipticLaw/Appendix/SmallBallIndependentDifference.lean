module

public import EllipticLaw.Appendix.FiberMeasureBounds
public import EllipticLaw.Appendix.CoordinateProjectionSmallBall
public import EllipticLaw.Appendix.StarPointwiseDifferences

/-! # Appendix A.3: conditioning on an independent copy preserves shift-uniform small balls -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_perturbation_smallBall {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℂ} {g : Ξ → ℂ} (hf : Measurable f) (hg : Measurable g) {C a : ℝ}
    (hSB : ∀ w : ℂ, HasPowerSmallBall μ (fun x => f x - w) C a) (w : ℂ) :
    HasPowerSmallBall (ν.prod μ) (fun p => f p.2 - g p.1 - w) C a := by
  intro t ht ht1
  let S : Set (Ξ × Ω) := {p | ‖f p.2 - g p.1 - w‖ ≤ t}
  have hS : MeasurableSet S := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hsec : ∀ y ∈ (Set.univ : Set Ξ), μ (Prod.mk y ⁻¹' S) ≤ ENNReal.ofReal (C * t ^ a) := by
    intro y _
    have he : Prod.mk y ⁻¹' S = {x | ‖f x - (g y + w)‖ ≤ t} := by
      ext x
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, sub_sub]
    rw [he]
    exact hSB (g y + w) t ht ht1
  have hh := product_fiber_measure_bound ν μ hS MeasurableSet.univ
    (show S ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hsec
  simpa only [measure_univ, one_mul] using hh

def coordinateDifferenceLaw {d : ℕ} (μ : Measure (Coordinates d)) : Measure (Coordinates d) :=
  Measure.map (fun p : Coordinates d × Coordinates d => p.2 - p.1) (μ.prod μ)

instance coordinateDifferenceLaw_probability {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (coordinateDifferenceLaw μ) := by
  unfold coordinateDifferenceLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem coordinateDifferenceLaw_projection_smallBall {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (l : Fin d → ℂ) {C a : ℝ}
    (hSB : ∀ w : ℂ, HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun i => x i) - w) C a)
    (w : ℂ) :
    HasPowerSmallBall (coordinateDifferenceLaw μ)
      (fun x => coordinateLinearForm l (fun i => x i) - w) C a := by
  have hf : Measurable (fun x : Coordinates d => coordinateLinearForm l (fun i => x i)) := by
    unfold coordinateLinearForm
    fun_prop
  have hh := independent_perturbation_smallBall μ μ hf hf hSB w
  intro t ht ht1
  have hT : Measurable (fun p : Coordinates d × Coordinates d => p.2 - p.1) := by fun_prop
  have hset : MeasurableSet {x : Coordinates d | ‖coordinateLinearForm l (fun i => x i) - w‖ ≤ t} := by
    apply measurableSet_le _ measurable_const
    fun_prop
  change (coordinateDifferenceLaw μ) {x | ‖coordinateLinearForm l (fun i => x i) - w‖ ≤ t} ≤ _
  rw [coordinateDifferenceLaw, Measure.map_apply hT hset]
  change (μ.prod μ) {p | ‖coordinateLinearForm l (fun i => (p.2 - p.1) i) - w‖ ≤ t} ≤ _
  simp_rw [← coordinateLinearForm_sub]
  exact hh t ht ht1

end EllipticLaw
