module

public import EllipticLaw.Appendix.InducedProfiles
public import EllipticLaw.Appendix.InducedRowAsymptotics
public import EllipticLaw.Appendix.MatchingRootPotentialConvergence
public import EllipticLaw.Appendix.MatchingSubtype

/-! # The actual matching potential along every sequence of good subsets -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem inducedProfile_row_le_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : SymmetricStochastic S) (J : Finset ι) (i : J) :
    (∑ j : J, inducedProfile S J i j) ≤ 1 := by
  rw [inducedProfile_row_sum]
  exact (Finset.sum_le_univ_sum_of_nonneg (fun j => hS.nonneg i j)).trans_eq (hS.row_sum i)

theorem goodSubset_mean_row_deviation {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (S : Profile ι) (hS : SymmetricStochastic S) (p : unitInterval)
    {δ β ρ : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hpδ : δ < (p : ℝ))
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    (∑ i : J, profileRowDeviation (inducedProfile S J) ρ (ρ * p) i) / J.card ≤
      ρ * (δ + β) / ((p : ℝ) - δ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (p : ℝ) - δ := sub_pos.mpr hpδ
  have hs := goodSubset_card_lower S p δ β J hJ
  have hj : (0 : ℝ) < J.card := (mul_pos hp hn).trans_le hs
  have hsum : (∑ i : J, profileRowDeviation (inducedProfile S J) ρ (ρ * p) i) ≤
      ρ * (Fintype.card ι : ℝ) * (δ + β) := by
    calc
      _ = ρ * ∑ i ∈ J, |(∑ j ∈ J, S i j) - (p : ℝ)| := by
        simp_rw [profileRowDeviation, inducedProfile_row_sum, ← mul_sub, abs_mul, abs_of_nonneg hρ]
        rw [← Finset.mul_sum]
        exact congrArg (fun a : ℝ => ρ * a)
          (Finset.sum_subtype J (fun _ => Iff.rfl) (fun i : ι => |(∑ j ∈ J, S i j) - (p : ℝ)|)).symm
      _ ≤ ρ * ∑ i, |(∑ j ∈ J, S i j) - (p : ℝ)| := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun i => abs_nonneg _)) hρ
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_left (goodSubset_total_row_deviation S hS p hδ J hJ) hρ).trans_eq (by ring)
  apply (div_le_div_iff₀ hj hp).mpr
  calc
    _ ≤ (ρ * (Fintype.card ι : ℝ) * (δ + β)) * ((p : ℝ) - δ) :=
      mul_le_mul_of_nonneg_right hsum hp.le
    _ = (ρ * (δ + β)) * (((p : ℝ) - δ) * (Fintype.card ι : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hρ (add_nonneg hδ hβ))

theorem goodSubset_mean_row_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => (∑ i : J n, profileRowDeviation (inducedProfile (S.S n) (J n)) ρ (ρ * p) i) /
      Fintype.card (J n)) atTop (nhds 0) := by
  have hδ := S.subsetTolerance_tendsto
  have hsmall : ∀ᶠ n in atTop, subsetTolerance (S.epsilon n) < (p : ℝ) :=
    (tendsto_order.mp hδ).2 _ hp
  have hupper : Tendsto (fun n => ρ *
      (subsetTolerance (S.epsilon n) + subsetTolerance (S.epsilon n)) /
        ((p : ℝ) - subsetTolerance (S.epsilon n))) atTop (nhds 0) := by
    have hd : Tendsto (fun n : ℕ => (p : ℝ) - subsetTolerance (S.epsilon n)) atTop
        (nhds ((p : ℝ) - 0)) := tendsto_const_nhds.sub hδ
    have hh := ((hδ.add hδ).const_mul ρ).div hd (by simpa only [sub_zero] using! hp.ne')
    simpa using! hh
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
    div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _))) _ hupper
  filter_upwards [hJ, hsmall] with n hn hs
  simpa only [Fintype.card_coe] using! goodSubset_mean_row_deviation (S.S n) (S.stochastic n) p
    (subsetTolerance_nonneg _) (subsetTolerance_nonneg _) hρ hs (J n) hn

theorem goodSubset_card_eventually_pos (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    ∀ᶠ n in atTop, 0 < Fintype.card (J n) := by
  filter_upwards [hJ, (tendsto_order.mp S.subsetTolerance_tendsto).2 _ hp] with n hn hs
  have hh := goodSubset_card_lower (S.S n) p _ _ (J n) hn
  have hpos : (0 : ℝ) < ((p : ℝ) - subsetTolerance (S.epsilon n)) * Fintype.card (Fin (n + 1)) := by
    exact mul_pos (sub_pos.mpr hs) (by exact_mod_cast Fintype.card_pos)
  have hc : (0 : ℝ) < (J n).card := hpos.trans_le hh
  simpa only [Fintype.card_coe] using! (Nat.cast_pos.mp hc)

theorem goodSubset_matching_logPotential_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)))
    (z : ℂ) (hz : z ∉ focalSegment ρ) :
    Tendsto (fun n => Real.log ‖matchingValue (S.S n) (ρ : ℂ) (J n) z‖ / (J n).card)
      atTop (nhds (semicirclePotential (ρ * p) z)) := by
  have hb : 0 ≤ ρ * (p : ℝ) := mul_nonneg hρ p.property.1
  have hbr : ρ * (p : ℝ) ≤ ρ := mul_le_of_le_one_right hρ p.property.2
  have hh := matching_logPotential_tendsto_of_mean_rows
    (fun n => inducedProfile (S.S n) (J n))
    (fun n => inducedProfile_nonneg (S.S n) (S.stochastic n).nonneg (J n))
    (fun n => inducedProfile_symmetric (S.S n) (S.stochastic n).symmetric (J n))
    (fun n i => inducedProfile_row_le_one (S.S n) (S.stochastic n) (J n) i)
    S.epsilon S.epsilon_nonneg (fun n i j => S.entry_le n i j) S.vanishing
    hρ hρ1 hb (hbr.trans hρ1) hbr (goodSubset_card_eventually_pos S p hp J hJ)
    (goodSubset_mean_row_tendsto S p hp hρ J hJ) z hz
  have he (n : ℕ) : matchingPolynomial (inducedProfile (S.S n) (J n)) (ρ : ℂ) Finset.univ =
      matchingPolynomial (S.S n) (ρ : ℂ) (J n) := by
    exact matchingPolynomial_subtype (S.S n) (ρ : ℂ) (J n)
  simp_rw [matchingValue, he] at hh
  simpa only [Fintype.card_coe] using! hh

end EllipticLaw
