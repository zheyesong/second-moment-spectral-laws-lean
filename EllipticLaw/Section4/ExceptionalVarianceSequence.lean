module
public import EllipticLaw.Section4.ExceptionalVarianceRescaling

/-! # Exceptional variances admit an explicit vanishing-cost diffuse rescaling -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def GeneralProfileSequence.background (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1))) : GeneralProfileSequence where
  S n := backgroundProfile (S.S n) (E n)
  nonneg n := backgroundProfile_nonneg (S.nonneg n) (E n)

def exceptionalScale (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1))) (n : ℕ) : ℝ :=
  Real.sqrt (exceptionalLogCost (S.S n) (E n)) + 1 / (n + 1 : ℝ)

def exceptionalReductionRows (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1))) (n : ℕ) : Fin (n + 1) → ℝ :=
  exceptionalRowReduction (S.S n) (E n) (exceptionalScale S E n)

theorem exceptionalScale_pos (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1))) (n : ℕ) : 0 < exceptionalScale S E n := by
  unfold exceptionalScale
  positivity

theorem exceptionalScale_tendsto (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hCost : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0)) :
    Tendsto (exceptionalScale S E) atTop (nhds 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hCost
  simp only [Function.comp_def, Real.sqrt_zero] at h
  change Tendsto (fun n => Real.sqrt (exceptionalLogCost (S.S n) (E n)) + 1 / (n + 1 : ℝ)) atTop (nhds 0)
  simpa only [add_zero] using h.add tendsto_one_div_add_atTop_nhds_zero_nat

theorem exceptionalReductionRows_nonneg (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1))) (n : ℕ) (i : Fin (n + 1)) :
    0 ≤ exceptionalReductionRows S E n i :=
  exceptionalRowReduction_nonneg (S.nonneg n) (E n) (exceptionalScale_pos S E n) i

theorem exceptionalReduction_cost_tendsto (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hCost : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0)) :
    Tendsto (fun n => rescalingCost (exceptionalReductionRows S E n) (fun _ => 0)) atTop (nhds 0) := by
  have hδ := exceptionalScale_tendsto S E hCost
  have hsmall : ∀ᶠ n in atTop, exceptionalScale S E n ≤ 1 :=
    (hδ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono (fun _ h => h.le)
  have hsqrt : Tendsto (fun n => Real.sqrt (exceptionalLogCost (S.S n) (E n))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hCost
  apply squeeze_zero' (Eventually.of_forall (fun n =>
    rescalingCost_nonneg _ _ (exceptionalReductionRows_nonneg S E n) (fun _ => le_refl _))) _ hsqrt
  filter_upwards [hsmall] with n hn
  have h := exceptionalRowReduction_cost_bound (S.nonneg n) (E n) (exceptionalScale_pos S E n) hn
  apply h.trans
  apply (div_le_iff₀ (exceptionalScale_pos S E n)).mpr
  have he := Real.sq_sqrt (exceptionalLogCost_nonneg (S.nonneg n) (E n))
  have hD : Real.sqrt (exceptionalLogCost (S.S n) (E n)) ≤ exceptionalScale S E n := by
    unfold exceptionalScale
    linarith [show 0 ≤ (1 : ℝ) / (n + 1 : ℝ) by positivity]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (exceptionalLogCost (S.S n) (E n))) (sub_nonneg.mpr hD)]

theorem exceptionalReduction_diffuse (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E))
    (hCost : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0)) :
    VanishingMaxEntry (S.rescale (exceptionalReductionRows S E) (fun _ _ => 0)) := by
  obtain ⟨ε, hε, hlim⟩ := hDiff
  refine ⟨fun n => ε n + exceptionalScale S E n, ?_, ?_⟩
  · intro n i j
    exact (exceptional_rescaled_entry_le (S.nonneg n) (E n) (exceptionalScale_pos S E n) i j).trans
      (add_le_add (hε n i j) (le_refl (exceptionalScale S E n)))
  · simpa only [add_zero] using hlim.add (exceptionalScale_tendsto S E hCost)

theorem exceptionalReduction_row_tails (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0)) :
    HasLogarithmicRowTails (S.rescale (exceptionalReductionRows S E) (fun _ _ => 0)) := by
  intro ε hε
  obtain ⟨R, hR, hRows⟩ := hRows (ε / 2) (half_pos hε)
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := hR.trans hr
  have hr0 : 0 < r := by linarith
  have hsmall := (exceptionalScale_tendsto S E hCost).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hRows r hr, hsmall] with n hn hδ
  have h := averageLogRows_le_of_row_le_add
    (rescaleProfile (S.S n) (exceptionalReductionRows S E n) (fun _ => 0))
    (backgroundProfile (S.S n) (E n))
    (rescaleProfile_nonneg _ (S.nonneg n) _ _) (backgroundProfile_nonneg (S.nonneg n) (E n))
    (exceptionalScale_pos S E n).le
    (exceptional_rescaled_row_le (S.nonneg n) (E n) (exceptionalScale_pos S E n)) hr0
  have hd : exceptionalScale S E n / r ^ 2 ≤ exceptionalScale S E n := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    nlinarith [mul_nonneg (exceptionalScale_pos S E n).le
      (show 0 ≤ r ^ 2 - 1 by nlinarith)]
  change averageLogRows (backgroundProfile (S.S n) (E n)) r ≤ ε / 2 at hn
  change averageLogRows (rescaleProfile (S.S n) (exceptionalReductionRows S E n) (fun _ => 0)) r ≤ ε
  linarith

theorem exists_exceptional_vanishing_cost_rescaling (S : GeneralProfileSequence)
    (E : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)))
    (hDiff : VanishingMaxEntry (S.background E)) (hRows : HasLogarithmicRowTails (S.background E))
    (hCost : Tendsto (fun n => exceptionalLogCost (S.S n) (E n)) atTop (nhds 0)) :
    ∃ r c : (n : ℕ) → Fin (n + 1) → ℝ,
      (∀ n i, 0 ≤ r n i) ∧ (∀ n i, 0 ≤ c n i) ∧
      VanishingMaxEntry (S.rescale r c) ∧ HasLogarithmicRowTails (S.rescale r c) ∧
      Tendsto (fun n => rescalingCost (r n) (c n)) atTop (nhds 0) :=
  ⟨exceptionalReductionRows S E, (fun _ _ => 0), exceptionalReductionRows_nonneg S E,
    (fun _ _ => le_refl _), exceptionalReduction_diffuse S E hDiff hCost,
    exceptionalReduction_row_tails S E hRows hCost, exceptionalReduction_cost_tendsto S E hCost⟩

end EllipticLaw.Section4
