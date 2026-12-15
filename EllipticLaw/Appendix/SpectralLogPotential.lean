module

public import EllipticLaw.Appendix.EmpiricalSpectralMeasure

/-! # The normalized log determinant is the empirical eigenvalue potential -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem log_norm_multiset_prod (s : Multiset ℂ) (hs : ∀ z ∈ s, z ≠ 0) :
    Real.log ‖s.prod‖ = (s.map (fun z => Real.log ‖z‖)).sum := by
  rw [Multiset.norm_prod, Real.log_multiset_prod]
  · simp only [Multiset.map_map, Function.comp_def]
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact norm_ne_zero_iff.mpr (hs z hz)

theorem characteristicDeterminant_eq_roots_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    characteristicDeterminant A z = (A.charpoly.roots.map (fun w => z - w)).prod := by
  rw [characteristicDeterminant, ← Matrix.eval_charpoly]
  exact (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic z

theorem characteristicDeterminant_root_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) (hz : characteristicDeterminant A z ≠ 0)
    {w : ℂ} (hw : w ∈ A.charpoly.roots) : z - w ≠ 0 := by
  intro hzw
  have he : z = w := sub_eq_zero.mp hzw
  have hr : A.charpoly.eval w = 0 := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hw
  apply hz
  rw [he, characteristicDeterminant, ← Matrix.eval_charpoly]
  exact hr

theorem log_characteristicDeterminant_eq_roots_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) (hz : characteristicDeterminant A z ≠ 0) :
    Real.log ‖characteristicDeterminant A z‖ =
      (A.charpoly.roots.map (fun w => Real.log ‖z - w‖)).sum := by
  rw [characteristicDeterminant_eq_roots_prod, log_norm_multiset_prod]
  · simp only [Multiset.map_map, Function.comp_def]
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hu
    exact characteristicDeterminant_root_ne A z hz hw

theorem normalizedLogDet_eq_empirical_potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) (hz : characteristicDeterminant A z ≠ 0) :
    normalizedLogDet A z = ∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure A := by
  rw [integral_empiricalEigenvalueMeasure, normalizedLogDet,
    log_characteristicDeterminant_eq_roots_sum A z hz]

end EllipticLaw
