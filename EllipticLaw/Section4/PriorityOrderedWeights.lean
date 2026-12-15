module

public import EllipticLaw.Section4.CompensatedEdgeWeights
public import Mathlib.Data.Finset.Sort

/-! # Available-column weights expressed through distinct real row priorities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_priority_order (t : ι → ℝ) (ht : Function.Injective t) :
    ∃ L : List ι, L.Nodup ∧ (∀ i, i ∈ L) ∧ L.Pairwise (fun i j => t i < t j) := by
  letI : LinearOrder ι := LinearOrder.lift' t ht
  let L : List ι := (Finset.univ : Finset ι).sort
  refine ⟨L, Finset.sort_nodup _ _, ?_, ?_⟩
  · intro i
    exact (Finset.mem_sort _).mpr (Finset.mem_univ i)
  · have hh := Finset.sortedLT_sort (Finset.univ : Finset ι)
    exact hh.pairwise

theorem priorImageSet_mem_iff (σ : Equiv.Perm ι) (L : List ι) (t : ι → ℝ)
    (hsort : L.Pairwise (fun i j => t i < t j)) (i : ι) (hi : i ∈ L) (j : ι) :
    j ∈ priorImageSet σ L i ↔ ∃ k ∈ L, t k < t i ∧ σ k = j := by
  induction L generalizing i with
  | nil => simp only [List.not_mem_nil] at hi
  | cons a L ih =>
      by_cases hai : a = i
      · subst i
        simp only [priorImageSet, if_pos rfl, if_true, Finset.notMem_empty, false_iff]
        rintro ⟨k, hk, hki, _⟩
        rcases List.mem_cons.mp hk with hka | hkL
        · subst k
          exact lt_irrefl _ hki
        · have hak := (List.pairwise_cons.mp hsort).1 k hkL
          exact (not_lt_of_ge hak.le) hki
      · have hiL : i ∈ L := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
        have htailSort := (List.pairwise_cons.mp hsort).2
        have htail : j ∈ priorImageSet σ L i ↔ ∃ k ∈ L, t k < t i ∧ σ k = j := by
          apply ih <;> assumption
        have hai' := (List.pairwise_cons.mp hsort).1 i hiL
        rw [priorImageSet, if_neg hai, Finset.mem_insert, htail]
        constructor
        · intro h
          rcases h with hja | ⟨k, hk, hki, hkj⟩
          · exact ⟨a, by simp, hai', hja.symm⟩
          · exact ⟨k, List.mem_cons_of_mem a hk, hki, hkj⟩
        · rintro ⟨k, hk, hki, hkj⟩
          rcases List.mem_cons.mp hk with hka | hkL
          · subst k
            exact Or.inl hkj.symm
          · exact Or.inr ⟨k, hkL, hki, hkj⟩

theorem priorImageSet_mem_iff_priority (σ : Equiv.Perm ι) (L : List ι) (t : ι → ℝ)
    (hsort : L.Pairwise (fun i j => t i < t j)) (hcover : ∀ i, i ∈ L) (i j : ι) :
    j ∈ priorImageSet σ L i ↔ t (σ.symm j) < t i := by
  rw [priorImageSet_mem_iff σ L t hsort i (hcover i) j]
  constructor
  · rintro ⟨k, _, hki, rfl⟩
    simpa only [σ.symm_apply_apply] using hki
  · intro h
    exact ⟨σ.symm j, hcover _, h, σ.apply_symm_apply j⟩

def priorityAvailableTotal (w : Profile ι) (F : Finset ι) (σ : Equiv.Perm ι)
    (t : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, if j ∈ F ∧ t i ≤ t (σ.symm j) then w i j else 0

theorem availableColumnTotal_eq_priority (w : Profile ι) (σ : Equiv.Perm ι)
    (L : List ι) (t : ι → ℝ) (hsort : L.Pairwise (fun i j => t i < t j))
    (hcover : ∀ i, i ∈ L) (i : ι) :
    availableColumnTotal w σ.support (priorImageSet σ L i) i =
      priorityAvailableTotal w σ.support σ t i := by
  unfold availableColumnTotal priorityAvailableTotal availableColumnWeight
  apply Finset.sum_congr rfl
  intro j _
  simp only [priorImageSet_mem_iff_priority σ L t hsort hcover i j, not_lt]

theorem permutation_entropy_priority_bound (P : FiniteLaw (Equiv.Perm ι))
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (hweights : ∀ σ, P.mass σ ≠ 0 → ∀ i ∈ σ.support, 0 < w i (σ i))
    (t : ι → ℝ) (ht : Function.Injective t) :
    P.entropy ≤ (∑ i, Real.binEntropy (activityProbability P i)) +
      ∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
        Real.log (priorityAvailableTotal w σ.support σ t i) - Real.log (w i (σ i)) else 0 := by
  obtain ⟨L, hL, hcover, hsort⟩ := exists_priority_order t ht
  have hh := permutation_entropy_prefix_bound P w hw hweights L hL hcover
  simp_rw [availableColumnTotal_eq_priority w _ L t hsort hcover] at hh
  exact hh

end EllipticLaw.Section4
