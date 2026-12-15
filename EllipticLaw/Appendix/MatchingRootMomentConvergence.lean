module

public import EllipticLaw.Appendix.MatchingRootMomentIdentity

/-! # Actual matching-root moments converge to Catalan moments

Profiles may have varying finite vertex types, as needed for induced subsets.
The assumptions are mean row convergence and a vanishing largest entry.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matchingRootMeasure_even_moment_tendsto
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
    Tendsto (fun n => ∫ w, w ^ (2 * k) ∂matchingRootMeasure (S n) (ρ : ℂ) Finset.univ)
      atTop (nhds (catalanMoment b k : ℂ)) := by
  have hh := matchingCavityMoment_mean_tendsto S hS hsym hrow ε hε hbound hvanish
    hρ hρ1 hb hb1 hpos hmean k
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have he (n : ℕ) : (∫ w, w ^ (2 * k) ∂matchingRootMeasure (S n) (ρ : ℂ) Finset.univ) =
      (((∑ i, matchingCavityMoment (S n) ρ Finset.univ i k) / Fintype.card (κ n) : ℝ) : ℂ) := by
    rw [matchingRootMeasure_even_moment, Finset.card_univ, Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [he]
  exact hc

theorem matchingRootMeasure_odd_moment_tendsto
    {κ : ℕ → Type*} [∀ n, LinearOrder (κ n)]
    (S : (n : ℕ) → Profile (κ n)) (ρ : ℝ) (J : (n : ℕ) → Finset (κ n)) (k : ℕ) :
    Tendsto (fun n => ∫ w, w ^ (2 * k + 1) ∂matchingRootMeasure (S n) (ρ : ℂ) (J n))
      atTop (nhds 0) := by
  simp only [matchingRootMeasure_odd_moment]
  exact tendsto_const_nhds

end EllipticLaw
