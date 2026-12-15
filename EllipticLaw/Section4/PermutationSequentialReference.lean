module

public import EllipticLaw.Section4.AvailableColumnSampler

/-! # A valid reference sampler along every supported permutation path -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def availableImageCost (w : Profile ι) (F : Finset ι) (σ : Equiv.Perm ι) : List ι → Finset ι → ℝ
  | [], _ => 0
  | i :: L, used => (if i ∈ F then Real.log (availableColumnTotal w F used i) - Real.log (w i (σ i)) else 0) +
      availableImageCost w F σ L (insert (σ i) used)

theorem permutation_tail_columns_available (σ : Equiv.Perm ι) (i : ι) (L : List ι) (used : Finset ι)
    (hL : (i :: L).Nodup) (hused : ∀ j ∈ i :: L, σ j ∉ used) :
    ∀ j ∈ L, σ j ∉ insert (σ i) used := by
  intro j hj hmem
  rcases Finset.mem_insert.mp hmem with hji | hju
  · have he := σ.injective hji
    rw [he] at hj
    exact (List.nodup_cons.mp hL).1 hj
  · exact hused j (List.mem_cons_of_mem i hj) hju

theorem permutation_available_reference_valid (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (σ : Equiv.Perm ι) (hweights : ∀ i ∈ σ.support, 0 < w i (σ i))
    (L : List ι) (used : Finset ι) (hL : L.Nodup) (hused : ∀ i ∈ L, σ i ∉ used) :
    0 < (sequentialImageLaw (fun i U => availableColumnLaw w hw σ.support U i) L used).mass
        (orderedImageHistory (fun i => σ i) L) ∧
      sequentialImageCost (fun i U => availableColumnLaw w hw σ.support U i) (fun i => σ i) L used =
        availableImageCost w σ.support σ L used := by
  induction L generalizing used with
  | nil =>
      simp [sequentialImageLaw, orderedImageHistory, sequentialImageCost, availableImageCost, FiniteLaw.dirac]
  | cons i L ih =>
      have htail := ih (insert (σ i) used) (List.nodup_cons.mp hL).2
        (permutation_tail_columns_available σ i L used hL hused)
      have hhead : 0 < (availableColumnLaw w hw σ.support used i).mass (σ i) ∧
          -Real.log ((availableColumnLaw w hw σ.support used i).mass (σ i)) =
            if i ∈ σ.support then Real.log (availableColumnTotal w σ.support used i) - Real.log (w i (σ i)) else 0 := by
        by_cases hi : i ∈ σ.support
        · have hjF := Equiv.Perm.apply_mem_support.mpr hi
          have hjU := hused i (by simp)
          have hwi := hweights i hi
          have hT := hwi.trans_le (selected_weight_le_available w hw σ.support used i (σ i) hjF hjU)
          refine ⟨availableColumnLaw_selected_pos w hw σ.support used i (σ i) hi hjF hjU hwi, ?_⟩
          rw [if_pos hi, availableColumnLaw_mass_of_active w hw σ.support used i (σ i) hi hT]
          rw [availableColumnWeight, if_pos ⟨hjF, hjU⟩, Real.log_div hwi.ne' hT.ne']
          ring
        · have hfix : σ i = i := by simpa only [Equiv.Perm.mem_support, not_not] using hi
          rw [availableColumnLaw_inactive w hw σ.support used i hi]
          simp [FiniteLaw.dirac, hfix, hi]
      refine ⟨?_, ?_⟩
      · exact mul_pos hhead.1 htail.1
      · change -Real.log ((availableColumnLaw w hw σ.support used i).mass (σ i)) +
          sequentialImageCost (fun j U => availableColumnLaw w hw σ.support U j) (fun j => σ j) L (insert (σ i) used) = _
        rw [hhead.2, htail.2]
        rfl

end EllipticLaw.Section4
