module

public import EllipticLaw.Section4.RevealedDiffuseEdges
public import EllipticLaw.Section4.DiffuseErrorLimit
public import EllipticLaw.Section4.LogRowThreshold

/-! # Uniform vanishing of normalized conditional edge energy, as in (4.32) -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniform_revealed_edge_diffuseness (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (M : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i)
        (bits : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) → Bool) (m : ℕ) (hm : 0 < m),
        (m : ℝ) ≤ M * (n + 1 : ℝ) →
        randomRevealAverage (activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))) bits m hm
          (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) / (n + 1 : ℝ) ≤ e n := by
  obtain ⟨ε, hε, he, hlim⟩ := S.exists_positive_vanishing_entry_bound hS
  obtain ⟨C, hC, hrow⟩ := S.log_row_threshold_linear_bound hlog hq₀
  let B := C + M * Real.log 2 + Real.exp (-1)
  let e : ℕ → ℝ := fun n => Real.sqrt (ε n / q₀) + 2 * B / Real.log (q₀ / ε n)
  refine ⟨e, diffuse_error_tendsto_zero hε hlim hq₀ B, ?_⟩
  have hsmall : ∀ᶠ n in atTop, ε n < q₀ := hlim.eventually (gt_mem_nhds hq₀)
  filter_upwards [hsmall] with n hn
  intro q hq bits m hm hmN
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hL : 0 < Real.log (q₀ / ε n) := Real.log_pos ((one_lt_div (hε n)).mpr hn)
  have hF := activity_gibbs_reveal_diffuse_bound (S.S n) q (S.nonneg n)
    (fun i => hq₀.trans_le (hq i)) hq₀ hq (hε n) hn (he n) bits m hm
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hF
  have hmL := mul_le_mul_of_nonneg_right hmN (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hinner : (∑ i, Real.log (1 + rowVarianceSum (S.S n) i / q₀)) +
      m * Real.log 2 + (n + 1 : ℝ) * Real.exp (-1) ≤ (n + 1 : ℝ) * B := by
    dsimp only [B]
    nlinarith [hrow n]
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)) hL.le
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ (n + 1 : ℝ) * Real.sqrt (ε n / q₀) +
        2 * ((n + 1 : ℝ) * B) / Real.log (q₀ / ε n) := by linarith
    _ = _ := by dsimp only [e]; ring

theorem revealed_edge_energy_normalized_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (M : ℝ)
    (q : (n : ℕ) → Fin (n + 1) → ℝ) (hq : ∀ n i, q₀ ≤ q n i)
    (bits : (n : ℕ) → Fin (n + 1) → Equiv.Perm (Fin (n + 1)) → Bool)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (hmN : ∀ n, (m n : ℝ) ≤ M * (n + 1 : ℝ)) :
    Tendsto (fun n =>
      randomRevealAverage (activityGibbsLaw (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i)))
        (bits n) (m n) (hm n) (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) / (n + 1 : ℝ))
      atTop (nhds 0) := by
  obtain ⟨e, he, hbound⟩ := uniform_revealed_edge_diffuseness S hS hlog hq₀ M
  let f : ℕ → ℝ := fun n =>
    randomRevealAverage (activityGibbsLaw (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i)))
      (bits n) (m n) (hm n) (fun Q => profileFrobeniusSq (activeEdgeMarginal Q)) / (n + 1 : ℝ)
  have hnonneg (n : ℕ) : 0 ≤ f n := by
    exact div_nonneg (randomRevealAverage_nonneg
      (activityGibbsLaw (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i)))
      (bits n) (m n) (hm n) (fun Q => profileFrobeniusSq (activeEdgeMarginal Q))
      (fun Q => profileFrobeniusSq_nonneg (activeEdgeMarginal Q))) (by positivity)
  have hupper : ∀ᶠ n in atTop, f n ≤ e n := by
    filter_upwards [hbound] with n hn
    exact hn (q n) (hq n) (bits n) (m n) (hm n) (hmN n)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hupper he

end EllipticLaw.Section4
