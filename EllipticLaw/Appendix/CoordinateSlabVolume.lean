module

public import EllipticLaw.Appendix.FiberMeasureBounds
public import EllipticLaw.Appendix.CovariancePreservation

/-! # Appendix A.3: the volume of a linear slab inside a coordinate cube -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realCoordinateCube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ R}

theorem realCoordinateCube_measurable (n : ℕ) (R : ℝ) : MeasurableSet (realCoordinateCube n R) := by
  have he : realCoordinateCube n R = ⋂ i : Fin n, {x : Fin n → ℝ | |x i| ≤ R} := by
    ext x
    simp [realCoordinateCube]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

theorem realCoordinateCube_volume (n : ℕ) (R : ℝ) :
    volume (realCoordinateCube n R) = ENNReal.ofReal (2 * R) ^ n := by
  have he : realCoordinateCube n R = Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R) := by
    ext x
    change (∀ i, |x i| ≤ R) ↔ ∀ i ∈ (Set.univ : Set (Fin n)), -R ≤ x i ∧ x i ≤ R
    simp only [Set.mem_univ, forall_const, abs_le]
  rw [he, volume_pi_pi]
  simp [Real.volume_Icc, two_mul]

theorem coordinateLinearForm_insertNth {n : ℕ} (a : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (t : ℝ) (x : Fin n → ℝ) :
    coordinateLinearForm a (i.insertNth t x) = a i * (t : ℂ) +
      coordinateLinearForm (fun k => a (i.succAbove k)) x := by
  unfold coordinateLinearForm
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem coordinate_slab_cube_volume_le {n : ℕ} (a : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (hai : a i ≠ 0) (w : ℂ) (R s : ℝ) :
    volume (realCoordinateCube (n + 1) R ∩ {x | ‖coordinateLinearForm a x - w‖ ≤ s}) ≤
      ENNReal.ofReal (2 * R) ^ n * ENNReal.ofReal (2 * s / ‖a i‖) := by
  let E := realCoordinateCube (n + 1) R ∩ {x | ‖coordinateLinearForm a x - w‖ ≤ s}
  let e := realCoordinateSplit n i
  let S := e.symm ⁻¹' E
  have hE : MeasurableSet E := by
    refine (realCoordinateCube_measurable _ _).inter (measurableSet_le ?_ measurable_const)
    unfold coordinateLinearForm
    fun_prop
  have hS : MeasurableSet S := e.symm.measurable hE
  have hout : S ⊆ realCoordinateCube n R ×ˢ Set.univ := by
    intro xt hxt
    rcases xt with ⟨x, t⟩
    refine ⟨?_, Set.mem_univ _⟩
    intro k
    have h := hxt.1 (i.succAbove k)
    simpa only [e, realCoordinateSplit_symm_apply, Fin.insertNth_apply_succAbove] using h
  have hsec : ∀ x ∈ realCoordinateCube n R,
      (volume : Measure ℝ) (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal (2 * s / ‖a i‖) := by
    intro x _
    have hsub : Prod.mk x ⁻¹' S ⊆
        {t : ℝ | ‖a i * (t : ℂ) + (coordinateLinearForm (fun k => a (i.succAbove k)) x - w)‖ ≤ s} := by
      intro t ht
      have hh := ht.2
      change ‖coordinateLinearForm a (e.symm (x, t)) - w‖ ≤ s at hh
      rw [realCoordinateSplit_symm_apply, coordinateLinearForm_insertNth] at hh
      simpa only [Set.mem_ofPred_eq, add_sub_assoc] using! hh
    exact (measure_mono hsub).trans (linear_sublevel_volume_le (a i)
      (coordinateLinearForm (fun k => a (i.succAbove k)) x - w) hai)
  have hpres := realCoordinateSplit_measurePreserving n i
  have hinv := MeasurePreserving.symm e hpres
  calc
    volume E = ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) S :=
      (hinv.measure_preimage hE.nullMeasurableSet).symm
    _ ≤ volume (realCoordinateCube n R) * ENNReal.ofReal (2 * s / ‖a i‖) :=
      product_fiber_measure_bound volume volume hS (realCoordinateCube_measurable n R) hout hsec
    _ = _ := by rw [realCoordinateCube_volume]

end EllipticLaw
