module

public import EllipticLaw.Section4.PriorityCoordinateSplit

/-! # Measurability and logarithmic integrability of available priority weights -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem priorityAvailableTotal_measurable (w : Profile ι) (F : Finset ι) (σ : Equiv.Perm ι) (i : ι) :
    Measurable (fun t : ι → ℝ => priorityAvailableTotal w F σ t i) := by
  unfold priorityAvailableTotal
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j ∈ F
  · simp only [hj, true_and]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply (σ.symm j)))
      measurable_const measurable_const
  · simp only [hj, false_and, if_false]
    exact measurable_const

theorem priorityAvailableTotal_nonneg (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F : Finset ι) (σ : Equiv.Perm ι) (t : ι → ℝ) (i : ι) :
    0 ≤ priorityAvailableTotal w F σ t i := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hw i j
  · exact le_rfl

theorem priorityAvailableTotal_le_sum (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F : Finset ι) (σ : Equiv.Perm ι) (t : ι → ℝ) (i : ι) :
    priorityAvailableTotal w F σ t i ≤ ∑ j, w i j := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact hw i j

theorem selected_weight_le_priorityTotal (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F : Finset ι) (σ : Equiv.Perm ι) (t : ι → ℝ) (i : ι) (hi : σ i ∈ F) :
    w i (σ i) ≤ priorityAvailableTotal w F σ t i := by
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if j ∈ F ∧ t i ≤ t (σ.symm j) then w i j else 0)
    (fun j _ => by split_ifs; exact hw i j; exact le_rfl) (Finset.mem_univ (σ i))
  simpa only [σ.symm_apply_apply, le_refl, and_true, if_pos hi, priorityAvailableTotal] using hh

theorem log_priorityTotal_abs_bound (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F : Finset ι) (σ : Equiv.Perm ι) (i : ι) (hi : σ i ∈ F) (hwi : 0 < w i (σ i)) (t : ι → ℝ) :
    |Real.log (priorityAvailableTotal w F σ t i)| ≤
      |Real.log (w i (σ i))| + |Real.log (∑ j, w i j)| := by
  have hlo := selected_weight_le_priorityTotal w hw F σ t i hi
  have hup := priorityAvailableTotal_le_sum w hw F σ t i
  have hpos := hwi.trans_le hlo
  have hl := Real.log_le_log hwi hlo
  have hu := Real.log_le_log hpos hup
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log (w i (σ i))), abs_nonneg (Real.log (∑ j, w i j))]
  · linarith [le_abs_self (Real.log (∑ j, w i j)), abs_nonneg (Real.log (w i (σ i)))]

theorem priorityAvailableTotal_integrable_comp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → ι → ℝ) (hT : Measurable T)
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j) (F : Finset ι) (σ : Equiv.Perm ι) (i : ι) :
    Integrable (fun x => priorityAvailableTotal w F σ (T x) i) μ := by
  apply (integrable_const (∑ j, w i j)).mono'
    ((priorityAvailableTotal_measurable w F σ i).comp hT).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    change ‖priorityAvailableTotal w F σ (T x) i‖ ≤ ∑ j, w i j
    rw [Real.norm_of_nonneg (priorityAvailableTotal_nonneg w hw F σ (T x) i)]
    exact priorityAvailableTotal_le_sum w hw F σ (T x) i)

theorem log_priorityTotal_integrable_comp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → ι → ℝ) (hT : Measurable T)
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j) (F : Finset ι) (σ : Equiv.Perm ι) (i : ι)
    (hi : σ i ∈ F) (hwi : 0 < w i (σ i)) :
    Integrable (fun x => Real.log (priorityAvailableTotal w F σ (T x) i)) μ := by
  apply (integrable_const (|Real.log (w i (σ i))| + |Real.log (∑ j, w i j)|)).mono'
    (Real.measurable_log.comp ((priorityAvailableTotal_measurable w F σ i).comp hT)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]
    exact log_priorityTotal_abs_bound w hw F σ i hi hwi (T x))

end EllipticLaw.Section4
