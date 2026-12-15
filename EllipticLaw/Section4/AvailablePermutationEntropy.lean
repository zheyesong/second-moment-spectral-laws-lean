module

public import EllipticLaw.Section4.PermutationSequentialReference
public import EllipticLaw.Section4.ConditionalSupport
public import EllipticLaw.Section4.PermutationRevealBudget

/-! # The deterministic-order entropy bound using available-column weights -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

theorem FiniteLaw.conditional_expect_dependent (P : FiniteLaw α) (f : α → β) (G : β → α → ℝ) :
    (∑ b, (P.map f).mass b * ∑ a, (P.condition f b).mass a * G b a) =
      ∑ a, P.mass a * G (f a) a := by
  simp only [Finset.mul_sum, ← mul_assoc, FiniteLaw.condition_mass_recover]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem permutation_fixed_support_entropy_available (P : FiniteLaw (Equiv.Perm ι))
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j) (F : Finset ι)
    (hF : ∀ σ, P.mass σ ≠ 0 → σ.support = F)
    (hweights : ∀ σ, P.mass σ ≠ 0 → ∀ i ∈ σ.support, 0 < w i (σ i))
    (L : List ι) (hL : L.Nodup) (hcover : ∀ i, i ∈ L) :
    P.entropy ≤ ∑ σ, P.mass σ * availableImageCost w F σ L ∅ := by
  let K := fun i U => availableColumnLaw w hw F U i
  have hinj : Function.Injective (fun σ : Equiv.Perm ι => orderedImageHistory (fun i => σ i) L) := by
    intro σ τ h
    apply Equiv.ext
    intro i
    exact (orderedImageHistory_eq_iff L (fun i => σ i) (fun i => τ i)).mp h i (hcover i)
  have hv (σ : Equiv.Perm ι) (hσ : P.mass σ ≠ 0) :
      0 < (sequentialImageLaw K L ∅).mass (orderedImageHistory (fun i => σ i) L) ∧
        sequentialImageCost K (fun i => σ i) L ∅ = availableImageCost w F σ L ∅ := by
    have hh := permutation_available_reference_valid w hw σ (hweights σ hσ) L ∅ hL
      (fun i _ => Finset.notMem_empty _)
    rw [hF σ hσ] at hh
    exact hh
  have hh := sequential_reference_entropy_bound P (fun σ i => σ i) K L ∅ hinj (fun σ hσ => (hv σ hσ).1)
  have he : (∑ σ, P.mass σ * sequentialImageCost K (fun i => σ i) L ∅) =
      ∑ σ, P.mass σ * availableImageCost w F σ L ∅ := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hσ : P.mass σ = 0
    · simp only [hσ, zero_mul]
    · rw [(hv σ hσ).2]
  rwa [he] at hh

theorem permutation_conditional_entropy_available (P : FiniteLaw (Equiv.Perm ι))
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (hweights : ∀ σ, P.mass σ ≠ 0 → ∀ i ∈ σ.support, 0 < w i (σ i))
    (L : List ι) (hL : L.Nodup) (hcover : ∀ i, i ∈ L) :
    P.conditionalEntropy (fun σ => σ.support) ≤
      ∑ σ, P.mass σ * availableImageCost w σ.support σ L ∅ := by
  have ht (F : Finset ι) :
      (P.map (fun σ => σ.support)).mass F * (P.condition (fun σ => σ.support) F).entropy ≤
        (P.map (fun σ => σ.support)).mass F *
          ∑ σ, (P.condition (fun σ => σ.support) F).mass σ * availableImageCost w F σ L ∅ := by
    by_cases hF : (P.map (fun σ => σ.support)).mass F = 0
    · simp only [hF, zero_mul, le_refl]
    · have hpos := lt_of_le_of_ne ((P.map (fun σ => σ.support)).nonneg F) (Ne.symm hF)
      apply mul_le_mul_of_nonneg_left _ hpos.le
      apply permutation_fixed_support_entropy_available _ w hw F
        (fun σ hσ => P.condition_support (fun σ => σ.support) F hpos hσ) ?_ L hL hcover
      intro σ hσ i hi
      apply hweights σ _ i hi
      intro hp
      exact hσ (P.condition_mass_eq_zero (fun σ => σ.support) F σ hp)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun F _ => ht F)
  rw [P.conditional_expect_dependent (fun σ => σ.support) (fun F σ => availableImageCost w F σ L ∅)] at hh
  exact hh

theorem permutation_support_entropy_le_binary (P : FiniteLaw (Equiv.Perm ι)) :
    (P.map (fun σ => σ.support)).entropy ≤ ∑ i, Real.binEntropy (activityProbability P i) := by
  let f := fun σ : Equiv.Perm ι => fun i => permutationActivityBit i σ
  let decode := fun v : ι → Bool => Finset.univ.filter (fun i => v i = true)
  have he : (P.map f).map decode = P.map (fun σ => σ.support) := by
    rw [FiniteLaw.map_comp]
    congr 1
  have hh := (P.map f).entropy_map_le decode
  rw [he] at hh
  have hv := P.entropy_vector_le f
  have ht : (∑ i, (P.map (fun σ => f σ i)).entropy) = ∑ i, Real.binEntropy (activityProbability P i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [FiniteLaw.entropy_bool]
    change Real.binEntropy ((P.map (permutationActivityBit i)).mass true) = _
    rw [permutationActivityBit_probability]
  exact hh.trans (hv.trans_eq ht)

theorem permutation_entropy_available_bound (P : FiniteLaw (Equiv.Perm ι))
    (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (hweights : ∀ σ, P.mass σ ≠ 0 → ∀ i ∈ σ.support, 0 < w i (σ i))
    (L : List ι) (hL : L.Nodup) (hcover : ∀ i, i ∈ L) :
    P.entropy ≤ (∑ i, Real.binEntropy (activityProbability P i)) +
      ∑ σ, P.mass σ * availableImageCost w σ.support σ L ∅ := by
  have he := P.entropy_chain_rule (fun σ => σ.support)
  have hh := permutation_conditional_entropy_available P w hw hweights L hL hcover
  have hs := permutation_support_entropy_le_binary P
  linarith

end EllipticLaw.Section4
