module

public import EllipticLaw.Appendix.GoodSubsetMatchingLimit
public import EllipticLaw.Appendix.UniformSequenceSelection

/-! # Uniform matching logarithmic-potential convergence on all good subsets -/

@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem goodSubsetFamily_eventually_nonempty (S : ProfileSequence) (p : unitInterval) :
    ∀ᶠ n in atTop, (goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n))
      (subsetTolerance (S.epsilon n))).Nonempty := by
  filter_upwards [(tendsto_order.mp (goodSample_probability_tendsto_one p S)).1 0 (by norm_num)] with n hn
  apply Finset.card_pos.mp
  by_contra hz
  have hc : (goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n))
      (subsetTolerance (S.epsilon n))).card = 0 := Nat.eq_zero_of_not_pos hz
  rw [goodSubsetFamily_card] at hc
  have he : goodChoices (S.S n) p (subsetTolerance (S.epsilon n))
      (subsetTolerance (S.epsilon n)) = ∅ := Finset.card_eq_zero.mp hc
  have hh := goodChoices_mass (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))
  rw [he, Finset.sum_empty] at hh
  linarith

theorem goodSubset_matching_logPotential_uniform (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : ℂ) (hz : z ∉ focalSegment ρ) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ J ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)),
      |Real.log ‖matchingValue (S.S n) (ρ : ℂ) J z‖ / J.card - semicirclePotential (ρ * p) z| < η := by
  apply uniform_real_limit_of_every_selection
    (fun n => (goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n))
      (subsetTolerance (S.epsilon n)) : Set (Finset (Fin (n + 1)))))
    (fun n J => Real.log ‖matchingValue (S.S n) (ρ : ℂ) J z‖ / J.card)
    (semicirclePotential (ρ * p) z)
  · exact goodSubsetFamily_eventually_nonempty S p
  · intro J hJ
    exact goodSubset_matching_logPotential_tendsto S p hp hρ hρ1 J hJ z hz

theorem goodSubset_card_fraction_tendsto (S : ProfileSequence) (p : unitInterval)
    (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => (J n).card / (n + 1 : ℝ)) atTop (nhds (p : ℝ)) := by
  apply (Metric.tendsto_nhds).mpr
  intro η hη
  filter_upwards [hJ, (tendsto_order.mp S.subsetTolerance_tendsto).2 η hη] with n hn hs
  have hh := (goodSubsetFamily_properties (S.S n) p _ _ (J n) hn).1
  simpa only [Real.dist_eq, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using! hh.trans hs

theorem goodSubset_matching_normalized_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)))
    (z : ℂ) (hz : z ∉ focalSegment ρ) :
    Tendsto (fun n => Real.log ‖matchingValue (S.S n) (ρ : ℂ) (J n) z‖ / (n + 1 : ℝ))
      atTop (nhds ((p : ℝ) * semicirclePotential (ρ * p) z)) := by
  have hh := (goodSubset_card_fraction_tendsto S p J hJ).mul
    (goodSubset_matching_logPotential_tendsto S p hp hρ hρ1 J hJ z hz)
  apply hh.congr'
  filter_upwards [goodSubset_card_eventually_pos S p hp J hJ] with n hn
  have hc : ((J n).card : ℝ) ≠ 0 := by
    exact_mod_cast (by simpa only [Fintype.card_coe] using! Nat.ne_of_gt hn)
  field_simp

theorem goodSubset_matching_normalized_uniform (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : ℂ) (hz : z ∉ focalSegment ρ) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ J ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)),
      |Real.log ‖matchingValue (S.S n) (ρ : ℂ) J z‖ / (n + 1 : ℝ) -
        (p : ℝ) * semicirclePotential (ρ * p) z| < η := by
  apply uniform_real_limit_of_every_selection
    (fun n => (goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n))
      (subsetTolerance (S.epsilon n)) : Set (Finset (Fin (n + 1)))))
    (fun n J => Real.log ‖matchingValue (S.S n) (ρ : ℂ) J z‖ / (n + 1 : ℝ))
    ((p : ℝ) * semicirclePotential (ρ * p) z)
  · exact goodSubsetFamily_eventually_nonempty S p
  · intro J hJ
    exact goodSubset_matching_normalized_tendsto S p hp hρ hρ1 J hJ z hz

end EllipticLaw
