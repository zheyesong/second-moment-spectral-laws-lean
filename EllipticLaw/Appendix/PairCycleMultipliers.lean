module

public import EllipticLaw.Appendix.CycleInterpolation
public import EllipticLaw.Appendix.CycleExpansion
public import EllipticLaw.Appendix.PairNondegeneracy

/-!
# Appendix A.1: reciprocal-pair multipliers along interpolation

Two-cycles have multiplier `gamma`; longer cycles have the real orientation
weight. All multipliers are positive and have uniform activity and logarithm
bounds independent of the dimension and cycle length.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def pairCycleMultiplier (P : PairLaw) (c : Equiv.Perm ι) : ℝ :=
  if c.support.card = 2 then P.gamma else
    if 3 ≤ c.support.card then directedCycleWeight P.kappa c else 1

theorem PairLaw.pairCycleMultiplier_pos (P : PairLaw) (c : Equiv.Perm ι) :
    0 < pairCycleMultiplier P c := by
  unfold pairCycleMultiplier
  split_ifs with htwo hlong
  · exact P.gamma_pos
  · exact directedCycleWeight_pos P.kappa_lt_one (by omega)
  · exact zero_lt_one

theorem cycleWeight_le_two {κ : ℂ} (hκ : ‖κ‖ ≤ 1) (p q : ℕ) : cycleWeight κ p q ≤ 2 := by
  have h := (abs_le.mp (cycleWeight_deviation_le κ p q)).2
  have hp : ‖κ‖ ^ (p + q) ≤ 1 := pow_le_one₀ (norm_nonneg _) hκ
  linarith

theorem PairLaw.pairCycleMultiplier_le (P : PairLaw) (c : Equiv.Perm ι) :
    pairCycleMultiplier P c ≤ max P.gamma 2 := by
  unfold pairCycleMultiplier
  split_ifs
  · exact le_max_left _ _
  · exact (cycleWeight_le_two P.kappa_lt_one.le _ _).trans (le_max_right _ _)
  · exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)

theorem PairLaw.interpolatedCycleMultiplier_le (P : PairLaw) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : Equiv.Perm ι) :
    interpolatedCycleMultiplier (pairCycleMultiplier P) t c ≤ max P.gamma 2 := by
  apply (interpolatedCycleMultiplier_le_max (pairCycleMultiplier P) P.pairCycleMultiplier_pos ht c).trans
  exact max_le ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)) (P.pairCycleMultiplier_le c)

theorem PairLaw.abs_log_longCycleMultiplier_le (P : PairLaw) {c : Equiv.Perm ι}
    (hc : 3 ≤ c.support.card) :
    |Real.log (pairCycleMultiplier P c)| ≤ 1 / (1 - ‖P.kappa‖) := by
  have hnot : c.support.card ≠ 2 := by omega
  simp only [pairCycleMultiplier, hnot, ite_false, hc, ite_true, directedCycleWeight]
  apply (abs_log_cycleWeight_le P.kappa_lt_one (by rw [cycleRiseCount_add_cycleFallCount]; omega)).trans
  apply div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) P.kappa_lt_one.le)
  exact sub_nonneg.mpr P.kappa_lt_one.le

def pairCycleLogBound (P : PairLaw) : ℝ := |Real.log P.gamma| + 1 / (1 - ‖P.kappa‖)

theorem PairLaw.pairCycleLogBound_nonneg (P : PairLaw) : 0 ≤ pairCycleLogBound P :=
  add_nonneg (abs_nonneg _) (one_div_nonneg.mpr (sub_nonneg.mpr P.kappa_lt_one.le))

theorem PairLaw.abs_log_pairCycleMultiplier_le (P : PairLaw) (c : Equiv.Perm ι) :
    |Real.log (pairCycleMultiplier P c)| ≤ pairCycleLogBound P := by
  unfold pairCycleLogBound
  by_cases htwo : c.support.card = 2
  · simp only [pairCycleMultiplier, htwo, ite_true]
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr P.kappa_lt_one.le))
  · by_cases hlong : 3 ≤ c.support.card
    · exact (P.abs_log_longCycleMultiplier_le hlong).trans (le_add_of_nonneg_left (abs_nonneg _))
    · simp only [pairCycleMultiplier, htwo, ite_false, hlong, Real.log_one, abs_zero]
      exact add_nonneg (abs_nonneg _) (one_div_nonneg.mpr (sub_nonneg.mpr P.kappa_lt_one.le))

theorem cycleMultiplier_pair_eq_weight (P : PairLaw) (σ : Equiv.Perm ι) :
    cycleMultiplier (pairCycleMultiplier P) σ = permutationCycleWeight P.gamma P.kappa σ := by
  classical
  have hentry (c : Equiv.Perm ι) : pairCycleMultiplier P c =
      (if c.support.card = 2 then P.gamma else 1) *
        (if 3 ≤ c.support.card then directedCycleWeight P.kappa c else 1) := by
    by_cases ht : c.support.card = 2
    · have hn : ¬3 ≤ c.support.card := by omega
      simp [pairCycleMultiplier, ht]
    · simp [pairCycleMultiplier, ht]
  unfold cycleMultiplier
  simp_rw [hentry]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter, Finset.prod_const]
  rfl

theorem weightedActivePartition_unit (S : Profile ι) (I : Finset ι) :
    weightedActivePartition S (fun _ => 1) I = permanentOn S I := by
  rw [weightedActivePartition_as_induced]
  simp only [cycleMultiplier, Finset.prod_const_one, one_mul]
  rfl

theorem weightedCyclePartition_unit_full (S : Profile ι) (τ z : ℂ) :
    weightedCyclePartition S τ z (fun _ => 1) Finset.univ = matchingPartition S τ z := by
  unfold weightedCyclePartition matchingPartition
  simp_rw [weightedActivePartition_unit]
  apply Finset.sum_congr rfl
  intro I _
  exact mul_comm _ _

variable {n : ℕ}

theorem weightedActivePartition_pair (P : PairLaw) (S : Profile (Fin n)) (I : Finset (Fin n)) :
    weightedActivePartition S (pairCycleMultiplier P) I = cyclePartitionOn S P.gamma P.kappa I := by
  rw [weightedActivePartition_as_induced]
  simp_rw [cycleMultiplier_pair_eq_weight]
  rfl

theorem secondMoment_eq_pair_weightedPartition (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      weightedCyclePartition S P.tau z (pairCycleMultiplier P) Finset.univ := by
  rw [secondMoment_cycle_expansion P D S hS hsym]
  unfold weightedCyclePartition
  rw [Finset.powerset_univ]
  simp_rw [weightedActivePartition_pair, Finset.compl_eq_univ_sdiff]

end EllipticLaw
