module

public import EllipticLaw.Section4.DiffuseProbabilityVectors
public import EllipticLaw.Section4.ActivityRowEntropy
public import EllipticLaw.Section4.PermutationRevealBudget

/-! # The finite diffuse active-edge bound in (4.32) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem activeEdgeMarginal_row_sq_sum (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (∑ j, (activeEdgeMarginal P i j) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), ((permutationRowLaw P i).mass j) ^ 2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [activeEdgeMarginal, permutationRowLaw_mass, h]

theorem activity_row_reference_offdiag_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ ε : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) (hε : ∀ i j, S i j ≤ ε) (i j : ι) (hij : i ≠ j) :
    (rowProbabilityLaw (activityMatrix S q) (activityMatrix_nonneg S q hS (fun i => (hq i).le))
      (activityMatrix_row_pos S q hS hq) i).mass j ≤ ε / q₀ := by
  rw [rowProbabilityLaw_mass, activityMatrix_row_sum]
  have he : activityMatrix S q i j = S i j := by
    simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
  rw [he]
  have hd : q₀ ≤ rowVarianceSum S i + q i := by linarith [rowVarianceSum_nonneg S hS i, hqq i]
  exact (div_le_div_of_nonneg_left (hS i j) hq₀ hd).trans
    (div_le_div_of_nonneg_right (hε i j) hq₀.le)

theorem diffuse_activity_edge_sq_sum (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ ε : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) (hε0 : 0 < ε) (hεq : ε < q₀) (hε : ∀ i j, S i j ≤ ε)
    (P : FiniteLaw (Equiv.Perm ι))
    (hsupport : ∀ i j, activityMatrix S q i j = 0 → edgeMarginal P i j = 0) :
    profileFrobeniusSq (activeEdgeMarginal P) ≤ (Fintype.card ι : ℝ) * Real.sqrt (ε / q₀) +
      2 * (activityRowRelativeEntropySum S q hS hq P + Fintype.card ι * Real.exp (-1)) /
        Real.log (q₀ / ε) := by
  let A := activityMatrix S q
  let hA := activityMatrix_nonneg S q hS (fun i => (hq i).le)
  let hrow := activityMatrix_row_pos S q hS hq
  have hδ : 0 < ε / q₀ := div_pos hε0 hq₀
  have hδ1 : ε / q₀ < 1 := (div_lt_one hq₀).mpr hεq
  have hr (i : ι) :
      (∑ j, (activeEdgeMarginal P i j) ^ 2) ≤ Real.sqrt (ε / q₀) +
        2 * ((permutationRowLaw P i).relativeEntropy (rowProbabilityLaw A hA hrow i) + Real.exp (-1)) /
          Real.log (q₀ / ε) := by
    rw [activeEdgeMarginal_row_sq_sum]
    have hs : ∀ j, (rowProbabilityLaw A hA hrow i).mass j = 0 → (permutationRowLaw P i).mass j = 0 := by
      intro j hj
      rw [rowProbabilityLaw_mass] at hj
      exact hsupport i j ((div_eq_zero_iff).mp hj |>.resolve_right (hrow i).ne')
    have hh := (permutationRowLaw P i).diffuse_coordinate_sq_sum_bound (rowProbabilityLaw A hA hrow i)
      (Finset.univ.filter (fun j => i ≠ j)) hδ hδ1
      (fun j hj => activity_row_reference_offdiag_bound S q hS hq hq₀ hqq hε i j (Finset.mem_filter.mp hj).2) hs
    simpa only [one_div_div, one_mul] using hh
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  apply hh.trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

end EllipticLaw.Section4
