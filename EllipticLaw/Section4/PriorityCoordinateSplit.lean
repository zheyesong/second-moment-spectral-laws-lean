module

public import EllipticLaw.Section4.UniformPriorities

/-! # Separating a row's own priority from all the other priorities -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev OtherPriorities (i : ι) := {j : ι // j ≠ i} → ℝ

def insertPriority (i : ι) (s : ℝ) (u : OtherPriorities i) : ι → ℝ :=
  fun j => if h : j = i then s else u ⟨j, h⟩

def prioritySplit (i : ι) : (ι → ℝ) ≃ᵐ (ℝ × OtherPriorities i) where
  toFun := fun t => (t i, fun j => t j.1)
  invFun := fun p => insertPriority i p.1 p.2
  left_inv := by
    intro t
    funext j
    by_cases h : j = i <;> simp [insertPriority, h]
  right_inv := by
    rintro ⟨s, u⟩
    apply Prod.ext
    · simp [insertPriority]
    · funext j
      simp only [insertPriority, dif_neg j.property]
  measurable_toFun := (measurable_pi_apply i).prodMk (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.1))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun p : ℝ × OtherPriorities i => insertPriority i p.1 p.2 j)
    by_cases h : j = i
    · simp only [insertPriority, dif_pos h]
      exact measurable_fst
    · simp only [insertPriority, dif_neg h]
      exact (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i})).comp measurable_snd

theorem insertPriority_measurable (i : ι) (s : ℝ) :
    Measurable (fun u : OtherPriorities i => insertPriority i s u) := by
  exact (prioritySplit i).symm.measurable.comp (measurable_const.prodMk measurable_id)

theorem prioritySplit_measurePreserving (i : ι) :
    MeasurePreserving (prioritySplit i) (priorityMeasure ι)
      (unitPriorityMeasure.prod (priorityMeasure {j : ι // j ≠ i})) := by
  letI : Unique {j : ι // j = i} :=
    ⟨⟨i, rfl⟩, fun j => Subtype.ext j.property⟩
  letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j => j = i)
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => unitPriorityMeasure) (fun j => j = i)
  have hsingle := measurePreserving_piUnique (fun _ : {j : ι // j = i} => unitPriorityMeasure)
  have hid : MeasurePreserving (id : OtherPriorities i → OtherPriorities i)
      (priorityMeasure {j : ι // j ≠ i}) (priorityMeasure {j : ι // j ≠ i}) := ⟨measurable_id, Measure.map_id⟩
  have hh := (hsingle.prod hid).comp hsplit
  exact hh

theorem integral_priority_split (i : ι) (f : (ι → ℝ) → ℝ) (hf : Integrable f (priorityMeasure ι)) :
    (∫ t, f t ∂priorityMeasure ι) =
      ∫ p : ℝ × OtherPriorities i, f (insertPriority i p.1 p.2)
        ∂(unitPriorityMeasure.prod (priorityMeasure {j : ι // j ≠ i})) := by
  have hh := (prioritySplit_measurePreserving i).symm
  exact (integral_comp_measurePreserving hh hf.aestronglyMeasurable).symm

theorem integral_unitPriority (f : ℝ → ℝ) :
    (∫ s, f s ∂unitPriorityMeasure) = ∫ s in (0 : ℝ)..1, f s := by
  rw [unitPriorityMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

theorem unitPriority_tail_real {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    unitPriorityMeasure.real (Ici s) = 1 - s := by
  have he : Ici s ∩ Icc (0 : ℝ) 1 = Icc s 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨hx, _, hx1⟩
      exact ⟨hx, hx1⟩
    · rintro ⟨hx, hx1⟩
      exact ⟨hx, hs.1.trans hx, hx1⟩
  rw [measureReal_def, unitPriorityMeasure, Measure.restrict_apply measurableSet_Ici, he,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]

end EllipticLaw.Section4
