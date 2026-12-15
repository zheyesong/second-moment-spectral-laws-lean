module

public import EllipticLaw.Section4.LogTailTightness

/-! # Eventual uniform tightness controls the entire sequence of probability measures -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem isTightMeasureSet_range_of_eventually_compact (ν : ℕ → ProbabilityMeasure ℂ)
    (hTail : ∀ ε : ENNReal, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧
      ∀ᶠ n in atTop, (ν n : Measure ℂ) Kᶜ ≤ ε) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure ℂ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hN⟩ := hTail ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hN
  have hEach (n : ℕ) : ∃ C : Set ℂ, IsCompact C ∧ (ν n : Measure ℂ) Cᶜ ≤ ε := by
    obtain ⟨C, hC, hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ν n : Measure ℂ))) ε hε
    exact ⟨C, hC, hm _ (Set.mem_singleton _)⟩
  choose C hC hCm using hEach
  let D := K ∪ ⋃ n ∈ (Finset.range N : Set ℕ), C n
  have hD : IsCompact D := hK.union ((Finset.range N).finite_toSet.isCompact_biUnion (fun n _ => hC n))
  refine ⟨D, hD, ?_⟩
  rintro κ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans (hN n hn)
  · have hn' : n ∈ (Finset.range N : Set ℕ) := by simpa only [Finset.mem_coe, Finset.mem_range] using! lt_of_not_ge hn
    have hCD : C n ⊆ D := by
      intro z hz
      exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨n, hn', hz⟩)
    exact (measure_mono (Set.compl_subset_compl.mpr hCD)).trans (hCm n)

theorem isTightMeasureSet_range_of_uniformCutoffTight (ν : ℕ → ProbabilityMeasure ℂ)
    (hTight : UniformCutoffTight (fun n => (ν n : Measure ℂ))) :
    IsTightMeasureSet (Set.range (fun n => (ν n : Measure ℂ))) := by
  apply isTightMeasureSet_range_of_eventually_compact
  intro ε hε
  by_cases hTop : ε = ⊤
  · subst ε
    exact ⟨∅, isCompact_empty, Eventually.of_forall (fun _ => le_top)⟩
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
    obtain ⟨T, hT⟩ := hTight ε.toReal hεr
    refine ⟨Metric.closedBall (0 : ℂ) (T + 1), isCompact_closedBall _ _, ?_⟩
    filter_upwards [hT] with n hn
    have hh := norm_compl_cutoff_bound (ν n : Measure ℂ) T
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hTop).mp (hh.trans hn.le)

theorem isCompact_closure_range_of_uniform_logarithmic_tails
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hTail : UniformLogarithmicTails (fun n => (ν n : Measure ℂ))) :
    IsCompact (closure (Set.range ν)) := by
  have ht := isTightMeasureSet_range_of_uniformCutoffTight ν
    (uniformCutoffTight_of_logarithmic_tails _ hLog hTail)
  have hSet : IsTightMeasureSet {((μ : ProbabilityMeasure ℂ) : Measure ℂ) | μ ∈ Set.range ν} := by
    convert ht using 1
    ext κ
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨μ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨ν n, ⟨n, rfl⟩, rfl⟩
  exact isCompact_closure_of_isTightMeasureSet hSet

theorem exists_weak_subsequence_of_uniform_logarithmic_tails
    (ν : ℕ → ProbabilityMeasure ℂ)
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (ν n))
    (hTail : UniformLogarithmicTails (fun n => (ν n : Measure ℂ))) :
    ∃ κ : ProbabilityMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (nhds κ) := by
  obtain ⟨κ, _, φ, hφ, hκ⟩ := (isCompact_closure_range_of_uniform_logarithmic_tails ν hLog hTail).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨κ, φ, hφ, hκ⟩

end EllipticLaw.Section4
