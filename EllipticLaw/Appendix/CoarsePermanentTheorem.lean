module

public import EllipticLaw.Appendix.EntropyCapacityBound

/-! # A proved supported coarse permanent inequality

The entropy bound `log per A ≥ Σ Q log(A/Q) - n` follows from stable
polynomial capacity. A positive perturbation and a finite-dimensional limit
allow zero matrix entries wherever the stochastic trial matrix also vanishes.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def positiveEntryRepair {ι : Type*} (A : Profile ι) (δ : ℝ) : Profile ι :=
  fun i j => A i j + δ

theorem positive_matrix_coarse_permanent_exp_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 < A i j) (hQ : SymmetricStochastic Q) :
    Real.exp (coarsePermanentEntropy A Q) ≤ Matrix.permanent A := by
  have hp := matrix_permanent_capacity_lower A hA
    (Real.exp (∑ i, ∑ j, Q i j*Real.log (A i j/Q i j))) (Real.exp_pos _).le
    (stochastic_matrix_capacity A Q hA hQ)
  convert hp using 1
  rw [← Real.exp_add]
  congr 1
  simp [coarsePermanentEntropy, sub_eq_add_neg]

theorem coarsePermanentEntropy_repair_tendsto {ι : Type*} [Fintype ι]
    (A Q : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hQ : ∀ i j, 0 ≤ Q i j) (hsupp : ∀ i j, A i j = 0 → Q i j = 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k => coarsePermanentEntropy (positiveEntryRepair A (δ k)) Q)
      atTop (nhds (coarsePermanentEntropy A Q)) := by
  unfold coarsePermanentEntropy
  apply Tendsto.sub_const
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  by_cases he : Q i j = 0
  · simp only [he, zero_mul]
    exact tendsto_const_nhds
  · have hQpos : 0 < Q i j := lt_of_le_of_ne (hQ i j) (Ne.symm he)
    have hApos : 0 < A i j := lt_of_le_of_ne (hA i j) (Ne.symm (mt (hsupp i j) he))
    have hlim : Tendsto (fun k => (A i j+δ k)/Q i j) atTop (nhds (A i j/Q i j)) := by
      simpa using (tendsto_const_nhds.add hδ).div_const (Q i j)
    exact (hlim.log (div_pos hApos hQpos).ne').const_mul (Q i j)

theorem permanent_positiveEntryRepair_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Profile ι) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k => Matrix.permanent (positiveEntryRepair A (δ k)))
      atTop (nhds (Matrix.permanent A)) := by
  unfold Matrix.permanent
  apply tendsto_finsetSum
  intro σ _
  apply tendsto_finsetProd
  intro i _
  simpa [positiveEntryRepair] using (tendsto_const_nhds.add hδ :
    Tendsto (fun k => A (σ i) i+δ k) atTop (nhds (A (σ i) i+0)))

theorem fin_supported_coarse_permanent_exp_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 ≤ A i j) (hQ : SymmetricStochastic Q)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) :
    Real.exp (coarsePermanentEntropy A Q) ≤ Matrix.permanent A := by
  let δ : ℕ → ℝ := fun k => 1/(k+1:ℝ)
  have hδ : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow := Real.continuous_exp.continuousAt.tendsto.comp
    (coarsePermanentEntropy_repair_tendsto A Q hA hQ.nonneg hsupp hδ)
  apply le_of_tendsto_of_tendsto hlow (permanent_positiveEntryRepair_tendsto A hδ)
  exact Filter.Eventually.of_forall (fun k => positive_matrix_coarse_permanent_exp_lower
    (positiveEntryRepair A (δ k)) Q
    (fun i j => add_pos_of_nonneg_of_pos (hA i j) (by dsimp [δ]; positivity)) hQ)

theorem fin_supported_coarse_permanent_lower {n : ℕ} (A Q : Profile (Fin n))
    (hA : ∀ i j, 0 ≤ A i j) (hQ : SymmetricStochastic Q)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) :
    coarsePermanentEntropy A Q ≤ Real.log (Matrix.permanent A) := by
  have hp := fin_supported_coarse_permanent_exp_lower A Q hA hQ hsupp
  have hh := Real.log_le_log (Real.exp_pos _) hp
  simpa only [Real.log_exp] using hh

theorem permanent_reindex_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Profile ι) (e : κ ≃ ι) :
    Matrix.permanent (fun i j => A (e i) (e j)) = Matrix.permanent A := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem coarsePermanentEntropy_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A Q : Profile ι) (e : κ ≃ ι) :
    coarsePermanentEntropy (fun i j => A (e i) (e j)) (fun i j => Q (e i) (e j)) =
      coarsePermanentEntropy A Q := by
  unfold coarsePermanentEntropy
  congr 1
  · apply Fintype.sum_equiv e
    intro i
    exact Equiv.sum_comp e (fun j : ι => Q (e i) j * Real.log (A (e i) j / Q (e i) j))
  · exact_mod_cast Fintype.card_congr e

theorem supported_coarse_permanent_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (A Q : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hQ : SymmetricStochastic Q)
    (hsupp : ∀ i j, A i j = 0 → Q i j = 0) :
    coarsePermanentEntropy A Q ≤ Real.log (Matrix.permanent A) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hQr : SymmetricStochastic (fun i j => Q (e i) (e j)) := by
    refine ⟨fun i j => hQ.nonneg _ _, fun i j => hQ.symmetric _ _, ?_⟩
    intro i
    rw [Equiv.sum_comp e, hQ.row_sum]
  have hh := fin_supported_coarse_permanent_lower
    (fun i j => A (e i) (e j)) (fun i j => Q (e i) (e j))
    (fun i j => hA _ _) hQr (fun i j => hsupp _ _)
  rw [coarsePermanentEntropy_reindex A Q e, permanent_reindex_equiv A e] at hh
  exact hh

end EllipticLaw
