module

public import EllipticLaw.Appendix.UniformCube
public import EllipticLaw.Appendix.UniformInterval

/-! # Appendix A.5: the uniform cube has independent uniform interval coordinates -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniformCube_ofLp_map (d : ℕ) {R : ℝ} (hR : 0 < R) :
    Measure.map WithLp.ofLp (uniformCube d R) = Measure.pi (fun _ : Fin d => uniformInterval R) := by
  have := uniformInterval_probability hR
  apply (Measure.pi_eq (μ := fun _ : Fin d => uniformInterval R) ?_).symm
  intro s hs
  have hm : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  rw [Measure.map_apply (PiLp.volume_preserving_ofLp (Fin d)).measurable hm,
    uniformCube, cond_apply (coordinateCube_measurable d R), coordinateCube_volume]
  have he : coordinateCube d R ∩ WithLp.ofLp ⁻¹' Set.pi Set.univ s =
      WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i => Set.Icc (-R) R ∩ s i) := by
    ext x
    change ((∀ i, |x i| ≤ R) ∧ ∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ s i) ↔
      ∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ Set.Icc (-R) R ∩ s i
    simp only [Set.mem_univ, forall_const, Set.mem_inter_iff, Set.mem_Icc, abs_le, forall_and]
  rw [he, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    ((MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Icc.inter (hs i))).nullMeasurableSet), volume_pi_pi]
  simp only [uniformInterval, cond_apply measurableSet_Icc, Real.volume_Icc]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow, sub_neg_eq_add, two_mul]

end EllipticLaw
