module

public import EllipticLaw.Appendix.MatchingRootWeakConvergence
public import EllipticLaw.GaussianReduction

/-! # Matching logarithmic potentials converge off the focal segment

The limiting potential is the integral against the explicit Catalan comparison
law. Its identification with the paper's closed semicircle formula is separate.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def semicirclePotential (b : ℝ) (z : ℂ) : ℝ :=
  ∫ x : ℝ, Real.log ‖z - (x : ℂ)‖ ∂semicircleMeasure b

theorem continuousOn_log_norm_real_sub_off_focal (ρ : ℝ) {z : ℂ} (hz : z ∉ focalSegment ρ) :
    ContinuousOn (fun x : ℝ => Real.log ‖z - (x : ℂ)‖)
      (Set.Icc (-semicircleScale ρ) (semicircleScale ρ)) := by
  apply ContinuousOn.log
  · exact (continuous_const.sub Complex.continuous_ofReal).norm.continuousOn
  · intro x hx
    apply norm_ne_zero_iff.mpr
    intro he
    apply hz
    rw [sub_eq_zero.mp he]
    exact ⟨rfl, hx.1, hx.2⟩

theorem semicirclePotential_kernel_integrable (b : ℝ) {z : ℂ} (hz : z ∉ focalSegment b) :
    Integrable (fun x : ℝ => Real.log ‖z - (x : ℂ)‖) (semicircleMeasure b) := by
  apply integrable_of_continuousOn_ae_Icc (semicircleMeasure b) _
    (continuousOn_log_norm_real_sub_off_focal b hz)
  filter_upwards [ae_semicircleMeasure_abs_le b] with x hx
  exact abs_le.mp hx

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem matchingRealRootMeasure_logPotential (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (J : Finset ι) (z : ℂ) (hz : matchingValue S (ρ : ℂ) J z ≠ 0) :
    (∫ x : ℝ, Real.log ‖z - (x : ℂ)‖ ∂matchingRealRootMeasure S ρ J) =
      Real.log ‖matchingValue S (ρ : ℂ) J z‖ / J.card := by
  have hf : Measurable (fun x : ℝ => Real.log ‖z - (x : ℂ)‖) := by fun_prop
  rw [matchingRealRootMeasure, integral_map (by fun_prop) hf.aestronglyMeasurable]
  calc
    _ = ∫ w : ℂ, Real.log ‖z - w‖ ∂matchingRootMeasure S (ρ : ℂ) J := by
      apply integral_congr_ae
      filter_upwards [ae_matchingRootMeasure_mem_focalSegment S hS hsym hrow ρ hρ J] with w hw
      have hr : (w.re : ℂ) = w := by
        apply Complex.ext
        · rfl
        · exact hw.1.symm
      rw [hr]
    _ = _ := matchingRootMeasure_logPotential S (ρ : ℂ) J z hz

theorem matching_logPotential_tendsto_of_mean_rows
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, LinearOrder (κ n)]
    (S : (n : ℕ) → Profile (κ n))
    (hS : ∀ n i j, 0 ≤ S n i j) (hsym : ∀ n i j, S n i j = S n j i)
    (hrow : ∀ n i, ∑ j, S n i j ≤ 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hbound : ∀ n i j, S n i j ≤ ε n)
    (hvanish : Tendsto ε atTop (nhds 0))
    {ρ b : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbr : b ≤ ρ)
    (hpos : ∀ᶠ n in atTop, 0 < Fintype.card (κ n))
    (hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S n) ρ b i) / Fintype.card (κ n))
      atTop (nhds 0)) (z : ℂ) (hz : z ∉ focalSegment ρ) :
    Tendsto (fun n => Real.log ‖matchingValue (S n) (ρ : ℂ) Finset.univ z‖ / Fintype.card (κ n))
      atTop (nhds (semicirclePotential b z)) := by
  have hh := matchingRealRootMeasure_continuous_test_tendsto S hS hsym hrow ε hε hbound hvanish
    hρ hρ1 hb hb1 hpos hmean (semicircleScale ρ) le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbr) (by norm_num))
    (fun x : ℝ => Real.log ‖z - (x : ℂ)‖) (continuousOn_log_norm_real_sub_off_focal ρ hz)
  have he (n : ℕ) : (∫ x : ℝ, Real.log ‖z - (x : ℂ)‖ ∂matchingRealRootMeasure (S n) ρ Finset.univ) =
      Real.log ‖matchingValue (S n) (ρ : ℂ) Finset.univ z‖ / Fintype.card (κ n) := by
    rw [matchingRealRootMeasure_logPotential (S n) (hS n) (hsym n) (hrow n) hρ _ z
      (matchingValue_ne_zero_off_focalSegment (S n) (hS n) (hsym n) (hrow n) ρ hρ hz _),
      Finset.card_univ]
  simp_rw [he] at hh
  exact hh

theorem matching_full_logPotential_tendsto (S : ProfileSequence) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : ℂ) (hz : z ∉ focalSegment ρ) :
    Tendsto (fun n => Real.log ‖matchingValue (S.S n) (ρ : ℂ) Finset.univ z‖ / (n + 1 : ℝ))
      atTop (nhds (semicirclePotential ρ z)) := by
  have hmean : Tendsto (fun n => (∑ i, profileRowDeviation (S.S n) ρ ρ i) / Fintype.card (Fin (n + 1)))
      atTop (nhds 0) := by
    have he (n : ℕ) : (∑ i, profileRowDeviation (S.S n) ρ ρ i) / Fintype.card (Fin (n + 1)) = 0 := by
      simp only [profileRowDeviation, (S.stochastic n).row_sum, mul_one, sub_self, abs_zero,
        Finset.sum_const_zero, zero_div]
    simp_rw [he]
    exact tendsto_const_nhds
  have hh := matching_logPotential_tendsto_of_mean_rows S.S
    (fun n => (S.stochastic n).nonneg) (fun n => (S.stochastic n).symmetric)
    (fun n i => ((S.stochastic n).row_sum i).le)
    S.epsilon S.epsilon_nonneg S.entry_le S.vanishing hρ hρ1 hρ hρ1 le_rfl
    (Filter.Eventually.of_forall (fun n => by simp)) hmean z hz
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using! hh

end EllipticLaw
