module

public import EllipticLaw.Appendix.SupportedPermanentInput
public import EllipticLaw.Appendix.InducedTrialAsymptotics
public import EllipticLaw.Appendix.GoodSubsetUniformMatching
public import EllipticLaw.Appendix.UniformAsymptoticSelection

/-! # The actual good-complement permanent rate from the finite supported inequality -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem goodSubset_complement_card_fraction_tendsto (S : ProfileSequence) (p : unitInterval)
    (J : (n : ℕ) → Finset (Fin (n+1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => ((J n)ᶜ.card:ℝ)/(n+1:ℝ)) atTop (nhds (1-(p:ℝ))) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (goodSubset_card_fraction_tendsto S p J hJ)
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have hcard : ((J n).card:ℝ)+((J n)ᶜ.card:ℝ) = (n+1:ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using Finset.card_add_card_compl (J n))
  field_simp
  linarith

theorem goodComplement_trial_trace_tendsto_zero (S : ProfileSequence) (p : unitInterval)
    (hp1 : (p:ℝ) < 1) (J : (n : ℕ) → Finset (Fin (n+1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => Matrix.trace (inducedTrial (S.S n) (1-p) (subsetTolerance (S.epsilon n))
      (S.epsilon n) (J n)ᶜ)/(n+1:ℝ)) atTop (nhds 0) := by
  apply squeeze_zero' _ _ (trialMassScale_tendsto S (sub_pos.mpr hp1))
  · filter_upwards [hJ] with n hn
    exact (goodComplement_trial_trace_bounds S p hp1 n (J n) hn).1
  · filter_upwards [hJ] with n hn
    exact (goodComplement_trial_trace_bounds S p hp1 n (J n) hn).2

theorem goodComplement_trial_trace_log_tendsto_zero (S : ProfileSequence) (p : unitInterval)
    (hp1 : (p:ℝ) < 1) (J : (n : ℕ) → Finset (Fin (n+1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n => (Matrix.trace (inducedTrial (S.S n) (1-p) (subsetTolerance (S.epsilon n))
      (S.epsilon n) (J n)ᶜ)/(n+1:ℝ))*Real.log (S.epsilon n)) atTop (nhds 0) := by
  have hh := goodComplement_trial_trace_abs_log_tendsto S p hp1 J hJ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hh.congr'
  filter_upwards [hJ] with n hn
  simp only [sub_zero,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (goodComplement_trial_trace_bounds S p hp1 n (J n) hn).1]

theorem goodComplement_trial_lowerRate_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp1 : (p:ℝ) < 1) (J : (n : ℕ) → Finset (Fin (n+1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n =>
      (Matrix.trace (inducedTrial (S.S n) (1-p) (subsetTolerance (S.epsilon n)) (S.epsilon n) (J n)ᶜ)*
        (Real.log (S.epsilon n)-1)+
       (((J n)ᶜ.card:ℝ)-Matrix.trace (inducedTrial (S.S n) (1-p) (subsetTolerance (S.epsilon n)) (S.epsilon n) (J n)ᶜ))*
        (Real.log (1-(p:ℝ)+subsetTolerance (S.epsilon n)+S.epsilon n)-1))/(n+1:ℝ))
      atTop (nhds ((1-(p:ℝ))*(Real.log (1-(p:ℝ))-1))) := by
  have hc : Tendsto (fun n => 1-(p:ℝ)+subsetTolerance (S.epsilon n)+S.epsilon n) atTop (nhds (1-(p:ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add S.subsetTolerance_tendsto).add S.vanishing
  have hlog := hc.log (sub_pos.mpr hp1).ne'
  have hCard := goodSubset_complement_card_fraction_tendsto S p J hJ
  have hTrace := goodComplement_trial_trace_tendsto_zero S p hp1 J hJ
  have hTraceLog := goodComplement_trial_trace_log_tendsto_zero S p hp1 J hJ
  have hh := ((hCard.mul (hlog.sub_const 1)).add hTraceLog).sub (hTrace.mul hlog)
  simp only [zero_mul,add_zero,sub_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  ring

theorem goodComplement_log_permanent_asymptoticLower
    (S : ProfileSequence) (p : unitInterval) (hp1 : (p:ℝ) < 1)
    (J : (n : ℕ) → Finset (Fin (n+1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    AsymptoticLower (fun n => Real.log (permanentOn (addDiagonal (S.S n) (fun _ => S.epsilon n)) (J n)ᶜ)/(n+1:ℝ))
      ((1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)) := by
  intro η hη
  have hRate := goodComplement_trial_lowerRate_tendsto S p hp1 J hJ
  filter_upwards [(tendsto_order.mp hRate).1 _ (by linarith :
    (1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)-η < (1-(p:ℝ))*(Real.log (1-(p:ℝ))-1))] with n hn
  have hc : 0 < 1-(p:ℝ)+subsetTolerance (S.epsilon n)+S.epsilon n :=
    by linarith [subsetTolerance_nonneg (S.epsilon n),S.epsilon_pos n]
  exact hn.le.trans (div_le_div_of_nonneg_right
    (inducedTrial_log_permanent_lower (S.S n) (S.stochastic n) (1-p)
      (subsetTolerance (S.epsilon n)) (S.epsilon n) (S.epsilon_pos n) hc (J n)ᶜ) (by positivity))

theorem goodComplement_log_permanent_uniform
    (S : ProfileSequence) (p : unitInterval) (hp1 : (p:ℝ) < 1) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ J ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)),
      (1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)-η ≤
        Real.log (permanentOn (addDiagonal (S.S n) (fun _ => S.epsilon n)) Jᶜ)/(n+1:ℝ) := by
  apply uniform_asymptoticLower_of_every_selection
    (fun n => (goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n)) :
      Set (Finset (Fin (n+1)))))
    (fun n J => Real.log (permanentOn (addDiagonal (S.S n) (fun _ => S.epsilon n)) Jᶜ)/(n+1:ℝ))
    ((1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)) (goodSubsetFamily_eventually_nonempty S p)
  exact fun J hJ => goodComplement_log_permanent_asymptoticLower S p hp1 J hJ

end EllipticLaw
