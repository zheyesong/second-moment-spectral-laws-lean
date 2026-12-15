module

public import EllipticLaw.Appendix.MatchingRealRootMeasure
public import EllipticLaw.Appendix.CompactMomentConvergence

/-! # Continuous-test convergence of the actual matching-root measures

Catalan moment convergence and a common compact interval identify the limit
with the explicit signed-square-root Beta comparison law. Profiles and their
finite vertex sets may vary with the sequence index.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matchingRealRootMeasure_moment_tendsto
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, LinearOrder (κ n)]
    (S : (n : ℕ) → Profile (κ n))
    (hS : ∀ n i j, 0 ≤ S n i j) (hsym : ∀ n i j, S n i j = S n j i)
    (hrow : ∀ n i, ∑ j, S n i j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hbound : ∀ n i j, S n i j ≤ ε n)
    (hvanish : Tendsto ε atTop (nhds 0))
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hpos : ∀ᶠ n in atTop, 0 < Fintype.card (κ n))
    (hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S n) ρ b i) / Fintype.card (κ n))
      atTop (nhds 0)) (k : ℕ) :
    Tendsto (fun n => ∫ x : ℝ, x ^ k ∂matchingRealRootMeasure (S n) ρ Finset.univ)
      atTop (nhds (∫ x : ℝ, x ^ k ∂semicircleMeasure b)) := by
  have hparity : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hparity with hk | hk
  · rw [hk, semicircleMeasure_even_moment hb]
    have he (n : ℕ) : (∫ x : ℝ, x ^ (2 * (k / 2)) ∂matchingRealRootMeasure (S n) ρ Finset.univ) =
        (∑ i, matchingCavityMoment (S n) ρ Finset.univ i (k / 2)) / Fintype.card (κ n) := by
      rw [matchingRealRootMeasure_even_moment (S n) (hS n) (hsym n) (hrow n) hρ,
        Finset.card_univ]
    simp_rw [he]
    exact matchingCavityMoment_mean_tendsto S hS hsym hrow ε hε hbound hvanish
      hρ hρ1 hb hb1 hpos hmean (k / 2)
  · rw [hk, semicircleMeasure_odd_moment]
    have he (n : ℕ) : (∫ x : ℝ, x ^ (2 * (k / 2) + 1) ∂matchingRealRootMeasure (S n) ρ Finset.univ) = 0 :=
      matchingRealRootMeasure_odd_moment (S n) (hS n) (hsym n) (hrow n) hρ _ _
    simp_rw [he]
    exact tendsto_const_nhds

theorem matchingRealRootMeasure_continuous_test_tendsto
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, LinearOrder (κ n)]
    (S : (n : ℕ) → Profile (κ n))
    (hS : ∀ n i j, 0 ≤ S n i j) (hsym : ∀ n i j, S n i j = S n j i)
    (hrow : ∀ n i, ∑ j, S n i j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hbound : ∀ n i j, S n i j ≤ ε n)
    (hvanish : Tendsto ε atTop (nhds 0))
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hpos : ∀ᶠ n in atTop, 0 < Fintype.card (κ n))
    (hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S n) ρ b i) / Fintype.card (κ n))
      atTop (nhds 0))
    (R : ℝ) (hRρ : semicircleScale ρ ≤ R) (hRb : semicircleScale b ≤ R)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-R) R)) :
    Tendsto (fun n => ∫ x, f x ∂matchingRealRootMeasure (S n) ρ Finset.univ)
      atTop (nhds (∫ x, f x ∂semicircleMeasure b)) := by
  let : ∀ n, IsFiniteMeasure (matchingRealRootMeasure (S n) ρ Finset.univ) := fun n => inferInstance
  have hμ (n : ℕ) : ∀ᵐ x ∂matchingRealRootMeasure (S n) ρ Finset.univ, x ∈ Set.Icc (-R) R := by
    filter_upwards [ae_matchingRealRootMeasure_abs_le (S n) (hS n) (hsym n) (hrow n) hρ Finset.univ]
      with x hx
    exact abs_le.mp (hx.trans hRρ)
  have hν : ∀ᵐ x ∂semicircleMeasure b, x ∈ Set.Icc (-R) R := by
    filter_upwards [ae_semicircleMeasure_abs_le b] with x hx
    exact abs_le.mp (hx.trans hRb)
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (matchingRealRootMeasure (S n) ρ Finset.univ) := by
    filter_upwards [hpos] with n hn
    apply matchingRealRootMeasure_probability
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ] using! hn
  exact continuous_test_integral_tendsto_of_compact_moments
    (fun n => matchingRealRootMeasure (S n) ρ Finset.univ) (semicircleMeasure b) hμ hν hprob
    (fun k => matchingRealRootMeasure_moment_tendsto S hS hsym hrow ε hε hbound hvanish
      hρ hρ1 hb hb1 hpos hmean k) f hf

theorem matchingRealRootMeasure_boundedContinuous_test_tendsto
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, LinearOrder (κ n)]
    (S : (n : ℕ) → Profile (κ n))
    (hS : ∀ n i j, 0 ≤ S n i j) (hsym : ∀ n i j, S n i j = S n j i)
    (hrow : ∀ n i, ∑ j, S n i j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hbound : ∀ n i j, S n i j ≤ ε n)
    (hvanish : Tendsto ε atTop (nhds 0))
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hpos : ∀ᶠ n in atTop, 0 < Fintype.card (κ n))
    (hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S n) ρ b i) / Fintype.card (κ n))
      atTop (nhds 0)) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂matchingRealRootMeasure (S n) ρ Finset.univ)
      atTop (nhds (∫ x, f x ∂semicircleMeasure b)) := by
  apply matchingRealRootMeasure_continuous_test_tendsto S hS hsym hrow ε hε hbound hvanish
    hρ hρ1 hb hb1 hpos hmean 2
  · unfold semicircleScale
    exact mul_le_of_le_one_right (by norm_num) ((Real.sqrt_le_one).mpr hρ1)
  · unfold semicircleScale
    exact mul_le_of_le_one_right (by norm_num) ((Real.sqrt_le_one).mpr hb1)
  · exact f.continuous.continuousOn

end EllipticLaw
