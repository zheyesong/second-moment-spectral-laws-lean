module

public import EllipticLaw.Section4.ReferenceFourthScalar

/-! # Reference fourth ratios and their total shared-edge excess -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def referenceFourthProfile (S : Profile ι) (q : ι → ℝ) (k : ℝ) : Profile ι :=
  fun i j => if i = j then diagonalReferenceRatio (q i) (S i i) k else k

theorem referenceFourthProfile_one_le (S : Profile ι) (q : ι → ℝ) {k : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hk : 1 ≤ k) :
    ∀ i j, 1 ≤ referenceFourthProfile S q k i j := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [referenceFourthProfile, ite_true] using diagonalReferenceRatio_one_le (hq i) (hS i i) hk
  · simpa only [referenceFourthProfile, if_neg hij] using hk

theorem referenceFourthProfile_upper (S : Profile ι) (q : ι → ℝ) {k K : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hK : 3 ≤ K) (hkK : k ≤ K) :
    ∀ i j, referenceFourthProfile S q k i j ≤ K := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [referenceFourthProfile, ite_true] using diagonalReferenceRatio_le (hq i) (hS i i) hK hkK
  · simpa only [referenceFourthProfile, if_neg hij] using hkK

theorem reference_shared_edge_pointwise_bound (S : Profile ι) (q : ι → ℝ) {M k ε : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hM : 0 < M) (hk : 1 ≤ k)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, S i j ≤ M * ε) (i j : ι) :
    (referenceFourthProfile S q k i j - 1) * referenceSecondProfile S q M i j ^ 2 ≤
      (k - 1) * ε * referenceSecondProfile S q M i j + if i = j then k * ε else 0 := by
  have hT := referenceSecondProfile_nonneg S q hS (fun i => (hq i).le) hM i j
  by_cases hij : i = j
  · subst j
    have hh := diagonalReferenceRatio_excess_bound (hq i) (hS i i) hM hk hε hε1 (hentry i i)
    have hh' : (referenceFourthProfile S q k i i - 1) * referenceSecondProfile S q M i i ^ 2 ≤ k * ε := by
      simpa only [referenceFourthProfile, referenceSecondProfile, ite_true] using! hh
    simp only [ite_true]
    have hp : 0 ≤ (k - 1) * ε * referenceSecondProfile S q M i i := by positivity
    linarith
  · simp only [referenceFourthProfile, if_neg hij, add_zero]
    have hh := referenceSecondProfile_off_diagonal S q hS (fun i => (hq i).le) hM hentry i j hij
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hT) (show 0 ≤ k - 1 by linarith)
    convert hb using 1 <;> ring

theorem reference_shared_edge_sum_bound (S : Profile ι) (q : ι → ℝ) {M k ε : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hM : 0 < M) (hk : 1 ≤ k)
    (hrow : ∀ i, ∑ j, S i j ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hentry : ∀ i j, S i j ≤ M * ε) :
    (∑ i, ∑ j, (referenceFourthProfile S q k i j - 1) * referenceSecondProfile S q M i j ^ 2) ≤
      (2 * k - 1) * Fintype.card ι * ε := by
  calc
    _ ≤ ∑ i, ∑ j, ((k - 1) * ε * referenceSecondProfile S q M i j + if i = j then k * ε else 0) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        reference_shared_edge_pointwise_bound S q hS hq hM hk hε hε1 hentry i j))
    _ = ∑ i, ((k - 1) * ε * (∑ j, referenceSecondProfile S q M i j) + k * ε) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ ≤ ∑ _i : ι, ((k - 1) * ε + k * ε) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (referenceSecondProfile_row_sum S q (fun i => (hq i).le) hM hrow i)
        (show 0 ≤ (k - 1) * ε by positivity)
      linarith
    _ = _ := by simp; ring

end EllipticLaw.Section4
