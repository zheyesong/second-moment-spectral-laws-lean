module

public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Resampling one coordinate preserves a finite independent product law -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory MeasureTheory.Measure Set

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateResampling_measurable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (i : ι) :
    Measurable (fun p : ((j : ι) → E j) × E i => Function.update p.1 i p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using! measurable_snd
  · simpa only [Function.update_of_ne hj] using! (measurable_pi_apply j).comp measurable_fst

theorem coordinateResampling_measurePreserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : ((j : ι) → E j) × E i => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm := coordinateResampling_measurable (E := E) i
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  let A : Set ((j : ι) → E j) := Set.pi Set.univ (fun j => if j = i then Set.univ else s j)
  have hA : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun j _ => by
    split_ifs
    · exact MeasurableSet.univ
    · exact hs j)
  have hpre : (fun p : ((j : ι) → E j) × E i => Function.update p.1 i p.2) ⁻¹'
      Set.pi Set.univ s = A ×ˢ s i := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · intro j _
        by_cases hj : j = i
        · simp [hj]
        · simpa only [ite_eq_right hj, Function.update_of_ne hj] using hp j (Set.mem_univ j)
      · simpa only [Function.update_self] using hp i (Set.mem_univ i)
    · rintro ⟨hp, hi⟩ j _
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hi
      · have hh := hp j (Set.mem_univ j)
        simpa only [ite_eq_right hj, Function.update_of_ne hj] using! hh
  rw [Measure.map_apply hm (MeasurableSet.pi Set.countable_univ (fun j _ => hs j)), hpre,
    Measure.prod_prod, Measure.pi_pi]
  have hfactor (j : ι) : μ j (if j = i then Set.univ else s j) =
      if j = i then 1 else μ j (s j) := by
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hfactor]
  have hi : (∏ j, if j = i then (1 : ℝ≥0∞) else μ j (s j)) * μ i (s i) = ∏ j, μ j (s j) := by
    calc
      _ = (∏ j, if j = i then (1 : ℝ≥0∞) else μ j (s j)) *
          (∏ j, if j = i then μ i (s i) else 1) := by simp
      _ = ∏ j, (if j = i then (1 : ℝ≥0∞) else μ j (s j)) *
          (if j = i then μ i (s i) else 1) := by rw [Finset.prod_mul_distrib]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj]
  exact hi

end EllipticLaw
