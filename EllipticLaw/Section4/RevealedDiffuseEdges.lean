module

public import EllipticLaw.Section4.DiffusePermutationMarginals
public import EllipticLaw.Section4.ActualPermutationReveals

/-! # Equation (4.32) for actual conditional Gibbs permutation edge marginals -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem activity_gibbs_reveal_diffuse_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ ε : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) (hε0 : 0 < ε) (hεq : ε < q₀) (hε : ∀ i j, S i j ≤ ε)
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (hm : 0 < m) :
    randomRevealAverage (activityGibbsLaw S q hS hq) bits m hm
      (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) ≤
      Fintype.card ι * Real.sqrt (ε / q₀) +
        2 * ((∑ i, Real.log (1 + rowVarianceSum S i / q₀)) + m * Real.log 2 +
          Fintype.card ι * Real.exp (-1)) / Real.log (q₀ / ε) := by
  let P := activityGibbsLaw S q hS hq
  let ρ := randomRevealLaw P bits m hm
  let K := randomRevealPosterior P bits m
  let C := (Fintype.card ι : ℝ) * Real.sqrt (ε / q₀)
  let c := 2 / Real.log (q₀ / ε)
  let E := (Fintype.card ι : ℝ) * Real.exp (-1)
  let D := activityRowRelativeEntropySum S q hS hq
  have hr (r : RandomRevealRecord ι m) :
      profileFrobeniusSq (activeEdgeMarginal (K r)) ≤ C + c * (D (K r) + E) := by
    have hs : ∀ i j, activityMatrix S q i j = 0 → edgeMarginal (K r) i j = 0 := by
      intro i j hij
      exact randomRevealPosterior_gibbs_edge_zero (activityMatrix S q)
        (activityMatrix_nonneg S q hS (fun i => (hq i).le))
        (activity_permanent_pos S q hS hq) bits m r i j hij
    have hh := diffuse_activity_edge_sq_sum S q hS hq hq₀ hqq hε0 hεq hε (K r) hs
    simpa only [C, c, D, E, div_mul_eq_mul_div] using hh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (hr r) (ρ.nonneg r))
  have hterm (r : RandomRevealRecord ι m) :
      ρ.mass r * (C + c * (D (K r) + E)) = ρ.mass r * C + c * (ρ.mass r * D (K r)) + ρ.mass r * (c * E) := by ring
  simp_rw [hterm] at hs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ρ.total, one_mul, one_mul, ← Finset.mul_sum] at hs
  have hD := activity_gibbs_reveal_row_entropy_bound S q hS hq hq₀ hqq bits m hm
  change (∑ r, ρ.mass r * D (K r)) ≤ _ at hD
  have hL : 0 < Real.log (q₀ / ε) := Real.log_pos ((one_lt_div hε0).mpr hεq)
  have hc : 0 ≤ c := div_nonneg (by norm_num) hL.le
  have hh := mul_le_mul_of_nonneg_left hD hc
  change (∑ r, ρ.mass r * profileFrobeniusSq (activeEdgeMarginal (K r))) ≤ _
  calc
    _ ≤ C + c * ((∑ r, ρ.mass r * D (K r)) + E) := by linarith
    _ ≤ C + c * ((∑ i, Real.log (1 + rowVarianceSum S i / q₀)) + m * Real.log 2 + E) := by linarith
    _ = _ := by dsimp only [C, c, E]; ring

theorem activity_gibbs_conditional_diffuse_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {q₀ ε : ℝ} (hq₀ : 0 < q₀)
    (hqq : ∀ i, q₀ ≤ q i) (hε0 : 0 < ε) (hεq : ε < q₀) (hε : ∀ i j, S i j ≤ ε)
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (hm : 0 < m) :
    (∑ r, ((randomRevealJoint (activityGibbsLaw S q hS hq) bits m hm).map Prod.fst).mass r *
      profileFrobeniusSq (activeEdgeMarginal
        (((randomRevealJoint (activityGibbsLaw S q hS hq) bits m hm).condition Prod.fst r).map Prod.snd))) ≤
      Fintype.card ι * Real.sqrt (ε / q₀) +
        2 * ((∑ i, Real.log (1 + rowVarianceSum S i / q₀)) + m * Real.log 2 +
          Fintype.card ι * Real.exp (-1)) / Real.log (q₀ / ε) := by
  rw [randomRevealJoint_conditional_average (activityGibbsLaw S q hS hq) bits m hm
    (fun Q => profileFrobeniusSq (activeEdgeMarginal Q))]
  exact activity_gibbs_reveal_diffuse_bound S q hS hq hq₀ hqq hε0 hεq hε bits m hm

end EllipticLaw.Section4
