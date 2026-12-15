module

public import EllipticLaw.Appendix.CoordinateSlabVolume

/-! # Bounded densities of coordinate projections restricted to a cube -/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realCoordinateForm {d : ℕ} (l : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, l i * x i

theorem realCoordinateForm_insertNth {n : ℕ} (l : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : ℝ) (x : Fin n → ℝ) :
    realCoordinateForm l (i.insertNth t x) = l i * t +
      realCoordinateForm (fun k => l (i.succAbove k)) x := by
  unfold realCoordinateForm
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem real_affine_preimage_volume {a b : ℝ} (ha : a ≠ 0) (A : Set ℝ) :
    volume ((fun t : ℝ => a * t + b) ⁻¹' A) =
      ENNReal.ofReal |a⁻¹| * volume A := by
  rw [show (fun t : ℝ => a * t + b) = (fun y => y + b) ∘ (a * ·) from rfl,
    Set.preimage_comp, Real.volume_preimage_mul_left ha]
  congr 1
  exact measure_preimage_add_right volume b A

theorem coordinate_projection_cube_preimage_volume_le {n : ℕ}
    (l : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : l i ≠ 0)
    (R : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    volume (realCoordinateCube (n + 1) R ∩ realCoordinateForm l ⁻¹' A) ≤
      ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal |(l i)⁻¹| * volume A := by
  let E := realCoordinateCube (n + 1) R ∩ realCoordinateForm l ⁻¹' A
  let e := realCoordinateSplit n i
  let S := e.symm ⁻¹' E
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  have hE : MeasurableSet E := (realCoordinateCube_measurable _ _).inter (hf hA)
  have hS : MeasurableSet S := e.symm.measurable hE
  have hout : S ⊆ realCoordinateCube n R ×ˢ Set.univ := by
    rintro ⟨x,t⟩ hxt
    refine ⟨?_, Set.mem_univ _⟩
    intro k
    have hh := hxt.1 (i.succAbove k)
    simpa only [e, realCoordinateSplit_symm_apply, Fin.insertNth_apply_succAbove] using hh
  have hsec : ∀ x ∈ realCoordinateCube n R,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal |(l i)⁻¹| * volume A := by
    intro x _
    have hsub : Prod.mk x ⁻¹' S ⊆
        (fun t : ℝ => l i * t + realCoordinateForm (fun k => l (i.succAbove k)) x) ⁻¹' A := by
      intro t ht
      have hh := ht.2
      change realCoordinateForm l (e.symm (x,t)) ∈ A at hh
      rwa [realCoordinateSplit_symm_apply, realCoordinateForm_insertNth] at hh
    exact (measure_mono hsub).trans_eq (real_affine_preimage_volume hi A)
  have hinv := MeasurePreserving.symm e (realCoordinateSplit_measurePreserving n i)
  calc
    volume E = ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) S :=
      (hinv.measure_preimage hE.nullMeasurableSet).symm
    _ ≤ volume (realCoordinateCube n R) *
        (ENNReal.ofReal |(l i)⁻¹| * volume A) :=
      product_fiber_measure_bound volume volume hS (realCoordinateCube_measurable n R) hout hsec
    _ = _ := by rw [realCoordinateCube_volume, mul_assoc]

theorem coordinate_projection_cube_map_density {n : ℕ}
    (l : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : l i ≠ 0) (R : ℝ) :
    (volume.restrict (realCoordinateCube (n + 1) R)).map (realCoordinateForm l) ≤
      (ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal |(l i)⁻¹|) • volume := by
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hf hA,
    Measure.restrict_apply (hf hA),
    Measure.smul_apply]
  simpa only [Set.inter_comm, smul_eq_mul] using
    coordinate_projection_cube_preimage_volume_le l i hi R hA

end EllipticLaw
