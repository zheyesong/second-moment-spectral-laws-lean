module

public import EllipticLaw.Section4.PriorityWeightIntegrability

/-! # Conditional means of available weights given one row priority -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_unitPriority_tail_indicator {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (∫ x, if s ≤ x then c else 0 ∂unitPriorityMeasure) = (1 - s) * c := by
  change (∫ x, (Ici s).indicator (fun _ : ℝ => c) x ∂unitPriorityMeasure) = _
  rw [integral_indicator_const c measurableSet_Ici, unitPriority_tail_real hs, smul_eq_mul]

theorem integral_priority_coordinate_tail {κ : Type*} [Fintype κ] (k : κ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (∫ u : κ → ℝ, if s ≤ u k then c else 0 ∂priorityMeasure κ) = (1 - s) * c := by
  have hm : Measurable (fun x : ℝ => if s ≤ x then c else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  have hh := integral_comp_measurePreserving (measurePreserving_eval (fun _ : κ => unitPriorityMeasure) k)
    hm.aestronglyMeasurable
  exact hh.trans (integral_unitPriority_tail_indicator hs c)

theorem priority_comparison_integrable (i k : ι) (s c : ℝ) :
    Integrable (fun u : OtherPriorities i => if s ≤ insertPriority i s u k then c else 0)
      (priorityMeasure {j : ι // j ≠ i}) := by
  have hm : Measurable (fun u : OtherPriorities i => insertPriority i s u k) :=
    (measurable_pi_apply k).comp (insertPriority_measurable i s)
  exact (integrable_const c).indicator (measurableSet_le measurable_const hm)

theorem integral_priority_comparison (i k : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    (∫ u : OtherPriorities i, if s ≤ insertPriority i s u k then c else 0
      ∂priorityMeasure {j : ι // j ≠ i}) = if k = i then c else (1 - s) * c := by
  by_cases hk : k = i
  · subst k
    simp [insertPriority]
  · simp only [insertPriority, dif_neg hk, if_neg hk]
    exact integral_priority_coordinate_tail (⟨k, hk⟩ : {j : ι // j ≠ i}) hs c

theorem priorityAvailableTotal_insert_mean (w : Profile ι) (F : Finset ι) (σ : Equiv.Perm ι)
    (i : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hi : σ i ∈ F) :
    (∫ u : OtherPriorities i, priorityAvailableTotal w F σ (insertPriority i s u) i
      ∂priorityMeasure {j : ι // j ≠ i}) =
      (1 - s) * (∑ j, if j ∈ F then w i j else 0) + s * w i (σ i) := by
  have hint (j : ι) : Integrable (fun u : OtherPriorities i =>
      if j ∈ F ∧ insertPriority i s u i ≤ insertPriority i s u (σ.symm j) then w i j else 0)
      (priorityMeasure {j : ι // j ≠ i}) := by
    by_cases hj : j ∈ F
    · simpa only [hj, true_and, insertPriority, dif_pos rfl, dite_true, if_true] using
        priority_comparison_integrable i (σ.symm j) s (w i j)
    · simp only [hj, false_and, if_false]
      exact integrable_const 0
  have hterm (j : ι) :
      (∫ u : OtherPriorities i, if j ∈ F ∧ insertPriority i s u i ≤ insertPriority i s u (σ.symm j)
        then w i j else 0 ∂priorityMeasure {j : ι // j ≠ i}) =
      (1 - s) * (if j ∈ F then w i j else 0) + (if j = σ i then s * w i (σ i) else 0) := by
    by_cases hj : j = σ i
    · subst j
      simp only [hi, true_and, σ.symm_apply_apply, le_refl, if_true]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    · have hpre : σ.symm j ≠ i := by
        intro h
        apply hj
        calc
          j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
          _ = σ i := congrArg σ h
      by_cases hjF : j ∈ F
      · simp only [hjF, true_and, if_true, if_neg hj, add_zero]
        have hh := integral_priority_comparison i (σ.symm j) hs (w i j)
        simpa only [insertPriority, dif_pos rfl, dite_true, if_true, dif_neg hpre, if_neg hpre] using hh
      · simp only [hjF, false_and, if_false, if_neg hj, mul_zero, add_zero, integral_zero]
  unfold priorityAvailableTotal
  rw [integral_finset_sum _ (fun j _ => hint j)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end EllipticLaw.Section4
