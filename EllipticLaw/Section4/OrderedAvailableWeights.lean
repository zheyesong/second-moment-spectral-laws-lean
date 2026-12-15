module

public import EllipticLaw.Section4.AvailablePermutationEntropy

/-! # The prefix-column form of the sequential reference entropy cost -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def priorImageSet (σ : Equiv.Perm ι) : List ι → ι → Finset ι
  | [], _ => ∅
  | j :: L, i => if j = i then ∅ else insert (σ j) (priorImageSet σ L i)

theorem availableImageCost_eq_sum (w : Profile ι) (F : Finset ι) (σ : Equiv.Perm ι)
    (L : List ι) (used : Finset ι) (hL : L.Nodup) :
    availableImageCost w F σ L used =
      ∑ i ∈ L.toFinset, if i ∈ F then
        Real.log (availableColumnTotal w F (used ∪ priorImageSet σ L i) i) - Real.log (w i (σ i)) else 0 := by
  induction L generalizing used with
  | nil => simp [availableImageCost]
  | cons i L ih =>
      have hnot : i ∉ L.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp hL).1
      rw [availableImageCost, List.toFinset_cons, Finset.sum_insert hnot,
        ih _ (List.nodup_cons.mp hL).2]
      congr 1
      · simp only [priorImageSet, if_pos rfl, if_true, Finset.union_empty]
      · apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≠ j := by
          intro he
          subst j
          exact hnot hj
        simp only [priorImageSet, if_neg hij, Finset.union_insert, Finset.insert_union]

theorem permutation_entropy_prefix_bound (P : FiniteLaw (Equiv.Perm ι))
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (hweights : ∀ σ, P.mass σ ≠ 0 → ∀ i ∈ σ.support, 0 < w i (σ i))
    (L : List ι) (hL : L.Nodup) (hcover : ∀ i, i ∈ L) :
    P.entropy ≤ (∑ i, Real.binEntropy (activityProbability P i)) +
      ∑ σ, P.mass σ * ∑ i, if i ∈ σ.support then
        Real.log (availableColumnTotal w σ.support (priorImageSet σ L i) i) - Real.log (w i (σ i)) else 0 := by
  have hh := permutation_entropy_available_bound P w hw hweights L hL hcover
  have he : L.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hcover i
  simp_rw [availableImageCost_eq_sum w _ _ L ∅ hL, Finset.empty_union, he] at hh
  exact hh

end EllipticLaw.Section4
