module

public import EllipticLaw.Appendix.BernoulliSubsets

/-! # Appendix A.2: the mass of an individual sampled subset -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι]

theorem bernoulli_bool_atom (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - p := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)

theorem subsetSampling_atom (p : unitInterval) (ω : ι → Bool) :
    (subsetSamplingMeasure p).real {ω} =
      (p : ℝ) ^ (sampledSubset ω).card * (1 - p : ℝ) ^ (Fintype.card ι - (sampledSubset ω).card) := by
  classical
  unfold Measure.real subsetSamplingMeasure
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, (bernoulliMeasure true false p).real {ω i}) = _
  simp_rw [bernoulli_bool_atom]
  rw [Finset.prod_ite]
  have htrue : Finset.univ.filter (fun i => ω i = true) = sampledSubset ω := rfl
  have hfalse : Finset.univ.filter (fun i => ¬ω i = true) = (sampledSubset ω)ᶜ := by
    ext i
    simp [sampledSubset]
  simp only [htrue, hfalse, Finset.prod_const, Finset.card_compl]

variable [DecidableEq ι]

def subsetChoiceEquiv : (ι → Bool) ≃ Finset ι where
  toFun := sampledSubset
  invFun J := fun i => decide (i ∈ J)
  left_inv ω := by
    funext i
    have h : i ∈ sampledSubset ω ↔ ω i = true := by classical simp [sampledSubset]
    cases hi : ω i <;> simp [h, hi]
  right_inv J := by
    classical
    ext i
    simp [sampledSubset]

end EllipticLaw
