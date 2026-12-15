module

public import EllipticLaw.Appendix.MatchingMomentComparison

/-! # Cavity-coefficient limits from mean row convergence

The fixed-order limit uses the actual matching ratios and only a vanishing
largest entry and mean row deviation. No semicircle convergence is assumed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matchingCavityMoment_mean_error_tendsto
    (S : (n : ℕ) → Profile (Fin (n + 1)))
    (hS : ∀ n i j, 0 ≤ S n i j) (hsym : ∀ n i j, S n i j = S n j i)
    (hrow : ∀ n i, ∑ j, S n i j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hbound : ∀ n i j, S n i j ≤ ε n)
    (hvanish : Tendsto ε atTop (nhds 0))
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S n) ρ b i) / (n + 1 : ℝ))
      atTop (nhds 0)) (k : ℕ) :
    Tendsto (fun n => (∑ i,
      |matchingCavityMoment (S n) ρ Finset.univ i k - catalanMoment b k|) / (n + 1 : ℝ))
      atTop (nhds 0) := by
  have htop : Tendsto (fun n =>
      (k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ) *
        ((∑ i, profileRowDeviation (S n) ρ b i) / (n + 1 : ℝ) + k * ε n)) atTop (nhds 0) := by
    simpa only [mul_zero, zero_add] using!
      (hmean.add (hvanish.const_mul (k : ℝ))).const_mul
        ((k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ))
  apply squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg (fun i hi => abs_nonneg _)) (by positivity))
    (fun n => ?_) htop
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using!
    matchingCavityMoment_mean_error (S n) (hS n) (hsym n) (hrow n) hρ hρ1 hb hb1
      (hε n) (hbound n) (by simp : 0 < Fintype.card (Fin (n + 1))) k

theorem matchingCavityMoment_mean_error_tendsto_variable_dimension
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
    Tendsto (fun n => (∑ i,
      |matchingCavityMoment (S n) ρ Finset.univ i k - catalanMoment b k|) / Fintype.card (κ n))
      atTop (nhds 0) := by
  have htop : Tendsto (fun n =>
      (k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ) *
        ((∑ i, profileRowDeviation (S n) ρ b i) / Fintype.card (κ n) + k * ε n))
      atTop (nhds 0) := by
    simpa only [mul_zero, zero_add] using!
      (hmean.add (hvanish.const_mul (k : ℝ))).const_mul
        ((k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
    div_nonneg (Finset.sum_nonneg (fun i hi => abs_nonneg _)) (by positivity))) _ htop
  filter_upwards [hpos] with n hn
  exact matchingCavityMoment_mean_error (S n) (hS n) (hsym n) (hrow n) hρ hρ1 hb hb1
    (hε n) (hbound n) hn k

theorem abs_finite_mean_sub_le_mean_abs {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (u : ℝ) (hι : 0 < Fintype.card ι) :
    |(∑ i, f i) / Fintype.card ι - u| ≤ (∑ i, |f i - u|) / Fintype.card ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι.ne'
  have he : (∑ i, f i) / Fintype.card ι - u = (∑ i, (f i - u)) / Fintype.card ι := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hc0 : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  rw [he, abs_div, abs_of_nonneg hc0]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem matchingCavityMoment_mean_tendsto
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
    Tendsto (fun n => (∑ i, matchingCavityMoment (S n) ρ Finset.univ i k) / Fintype.card (κ n))
      atTop (nhds (catalanMoment b k)) := by
  have hh := matchingCavityMoment_mean_error_tendsto_variable_dimension S hS hsym hrow ε hε hbound
    hvanish hρ hρ1 hb hb1 hpos hmean k
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hpos, (tendsto_order.mp hh).2 δ hδ] with n hn hsmall
  have hbnd := abs_finite_mean_sub_le_mean_abs
    (fun i => matchingCavityMoment (S n) ρ Finset.univ i k) (catalanMoment b k) hn
  simpa only [Real.dist_eq] using! hbnd.trans_lt hsmall

end EllipticLaw
