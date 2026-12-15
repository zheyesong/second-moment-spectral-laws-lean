module

public import EllipticLaw.Section4.FractionRevealDepth

/-! # Vanishing normalized conditional entropy excess after activity reveals -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def revealedActiveEntropyGap (P : FiniteLaw (Equiv.Perm ι)) (m : ℕ) (hm : 0 < m) : ℝ :=
  randomRevealAverage P permutationActivityBit m hm (fun Q => Q.entropy) -
    randomRevealAverage P permutationActivityBit m hm (fun Q => activeEdgeEntropy (activeEdgeMarginal Q))

theorem revealedActiveEntropyGap_bound (P : FiniteLaw (Equiv.Perm ι)) (m : ℕ) (hm : 0 < m)
    {δ e C : ℝ} (hδ : 0 < δ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hx : randomRevealAverage P permutationActivityBit m hm
      (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) ≤ (Fintype.card ι : ℝ) * e)
    (hK : randomRevealAverage P permutationActivityBit m hm
      (fun Q => profileFrobeniusSq (activityCovariance Q)) ≤ (Fintype.card ι : ℝ) * C) :
    revealedActiveEntropyGap P m hm ≤ (Fintype.card ι : ℝ) * (2 * δ + normalizedEntropyNormError e C δ) :=
  normalized_mean_entropy_bound (randomRevealLaw P permutationActivityBit m hm)
    (randomRevealPosterior P permutationActivityBit m) hδ he hC hx hK

theorem uniform_revealed_entropy_regularized_bound (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ c δ : ℝ} (hq₀ : 0 < q₀) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i),
        max 0 (revealedActiveEntropyGap
          (activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i)))
          (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)) / (n + 1 : ℝ) ≤ 2 * δ + e n := by
  obtain ⟨a, ha, hbound⟩ := uniform_revealed_edge_diffuseness S hS hlog hq₀ (c + 1)
  let C := Real.log 2 / (8 * c)
  refine ⟨fun n => normalizedEntropyNormError (a n) C δ,
    normalizedEntropyNormError_tendsto ha C δ, ?_⟩
  filter_upwards [hbound] with n hn
  intro q hq
  let P := activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))
  let m := fractionRevealDepth c n
  have hm : 0 < m := fractionRevealDepth_pos hc n
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hx := hn q hq permutationActivityBit m hm (fractionRevealDepth_upper hc.le n)
  change randomRevealAverage P permutationActivityBit m hm
    (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) / (n + 1 : ℝ) ≤ a n at hx
  have hx0 := randomRevealAverage_nonneg P permutationActivityBit m hm
    (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) (fun Q => profileFrobeniusSq_nonneg _)
  have ha0 : 0 ≤ a n := (div_nonneg hx0 hN.le).trans hx
  have hC : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hx' := (div_le_iff₀ hN).mp hx
  have hk := fractionRevealDepth_covariance_bound hc n P
  have hh := revealedActiveEntropyGap_bound P m hm hδ ha0 hC
    (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_comm] using hx')
    (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, C] using hk)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hh
  apply (div_le_iff₀ hN).mpr
  apply max_le
  · exact mul_nonneg (add_nonneg (by positivity) (normalizedEntropyNormError_nonneg _ _ hδ)) hN.le
  · nlinarith

theorem revealed_entropy_excess_normalized_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ c : ℝ} (hq₀ : 0 < q₀) (hc : 0 < c)
    (q : (n : ℕ) → Fin (n + 1) → ℝ) (hq : ∀ n i, q₀ ≤ q n i) :
    Tendsto (fun n => max 0 (revealedActiveEntropyGap
      (activityGibbsLaw (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i)))
      (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)) / (n + 1 : ℝ)) atTop (nhds 0) := by
  apply tendsto_zero_of_regularized_bounds
  · intro n
    exact div_nonneg (le_max_left _ _) (by positivity)
  · intro δ hδ
    obtain ⟨e, he, hbound⟩ := uniform_revealed_entropy_regularized_bound S hS hlog hq₀ hc hδ
    refine ⟨e, he, ?_⟩
    filter_upwards [hbound] with n hn
    exact hn (q n) (hq n)

theorem uniform_revealed_entropy_excess (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ c ε : ℝ} (hq₀ : 0 < q₀) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i),
      max 0 (revealedActiveEntropyGap
        (activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i)))
        (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)) / (n + 1 : ℝ) ≤ ε := by
  obtain ⟨e, he, hbound⟩ := uniform_revealed_entropy_regularized_bound S hS hlog hq₀ hc
    (show 0 < ε / 8 by linarith)
  have he' : ∀ᶠ n in atTop, e n < ε / 2 := he.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  filter_upwards [hbound, he'] with n hn hn'
  intro q hq
  have hh := hn q hq
  linarith

theorem entropy_le_revealed_active_entropy (P : FiniteLaw (Equiv.Perm ι)) (m : ℕ) (hm : 0 < m) :
    P.entropy ≤ randomRevealAverage P permutationActivityBit m hm
      (fun Q => activeEdgeEntropy (activeEdgeMarginal Q)) + (m : ℝ) * Real.log 2 +
        max 0 (revealedActiveEntropyGap P m hm) := by
  have hh := permutation_reveal_information_cost P m hm
  have hg := le_max_right 0 (revealedActiveEntropyGap P m hm)
  unfold revealedActiveEntropyGap at hg ⊢
  linarith

theorem uniform_gibbs_entropy_active_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ c ε : ℝ} (hq₀ : 0 < q₀) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i),
      let P := activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))
      P.entropy ≤ randomRevealAverage P permutationActivityBit
        (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
        (fun Q => activeEdgeEntropy (activeEdgeMarginal Q)) +
        (n + 1 : ℝ) * (c * Real.log 2 + ε) + Real.log 2 := by
  filter_upwards [uniform_revealed_entropy_excess S hS hlog hq₀ hc hε] with n hn
  intro q hq P
  have hh := entropy_le_revealed_active_entropy P (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
  have he := (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mp (hn q hq)
  have hm := fractionRevealDepth_information_bound hc.le n
  nlinarith

end EllipticLaw.Section4
