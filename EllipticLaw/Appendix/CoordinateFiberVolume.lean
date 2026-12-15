module

public import EllipticLaw.Appendix.CoordinateSlabVolume

/-! # Appendix A.3: a general one-coordinate sublevel bound inside a cube -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinate_cube_fiber_volume_bound {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℂ)
    (hf : Measurable f) (i : Fin (n + 1)) (R s : ℝ) {B : ℝ≥0∞}
    (hsec : ∀ x : Fin n → ℝ, volume {t : ℝ | t ∈ Set.Icc (-R) R ∧ ‖f (i.insertNth t x)‖ ≤ s} ≤ B) :
    volume (realCoordinateCube (n + 1) R ∩ {x | ‖f x‖ ≤ s}) ≤ ENNReal.ofReal (2 * R) ^ n * B := by
  let E := realCoordinateCube (n + 1) R ∩ {x | ‖f x‖ ≤ s}
  let e := realCoordinateSplit n i
  let S := e.symm ⁻¹' E
  have hE : MeasurableSet E := (realCoordinateCube_measurable _ _).inter (measurableSet_le hf.norm measurable_const)
  have hS : MeasurableSet S := e.symm.measurable hE
  have hout : S ⊆ realCoordinateCube n R ×ˢ Set.univ := by
    intro xt hxt
    rcases xt with ⟨x, t⟩
    refine ⟨?_, Set.mem_univ _⟩
    intro k
    have h := hxt.1 (i.succAbove k)
    simpa only [e, realCoordinateSplit_symm_apply, Fin.insertNth_apply_succAbove] using h
  have hsections : ∀ x ∈ realCoordinateCube n R, volume (Prod.mk x ⁻¹' S) ≤ B := by
    intro x _
    apply (measure_mono ?_).trans (hsec x)
    intro t ht
    have hc := ht.1 i
    have hq := ht.2
    change |e.symm (x, t) i| ≤ R at hc
    change ‖f (e.symm (x, t))‖ ≤ s at hq
    simp only [e, realCoordinateSplit_symm_apply, Fin.insertNth_apply_same] at hc hq
    exact ⟨abs_le.mp hc, hq⟩
  have hpres := realCoordinateSplit_measurePreserving n i
  have hinv := MeasurePreserving.symm e hpres
  calc
    volume E = ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) S :=
      (hinv.measure_preimage hE.nullMeasurableSet).symm
    _ ≤ volume (realCoordinateCube n R) * B :=
      product_fiber_measure_bound volume volume hS (realCoordinateCube_measurable n R) hout hsections
    _ = _ := by rw [realCoordinateCube_volume]

end EllipticLaw
