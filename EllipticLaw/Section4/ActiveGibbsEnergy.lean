module

public import EllipticLaw.Section4.BalancedEdgeFunctional
public import EllipticLaw.Section4.RevealLinearAverages
public import EllipticLaw.Section4.ActivityRowEntropy
public import EllipticLaw.Section4.ConditionalSupport

/-! # Mean activity weights and the active-edge variational functional -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activeActivityEnergy (S : Profile ι) (q : ι → ℝ) (P : FiniteLaw (Equiv.Perm ι)) : ℝ :=
  (∑ i, ∑ j, activeEdgeMarginal P i j * Real.log (S i j)) +
    ∑ i, (1 - activityProbability P i) * Real.log (q i)

theorem activeActivityEnergy_eq_edge_energy (S : Profile ι) (q : ι → ℝ)
    (hdiag : ∀ i, S i i = 0) (P : FiniteLaw (Equiv.Perm ι)) :
    activeActivityEnergy S q P = ∑ i, ∑ j, edgeMarginal P i j * Real.log (activityMatrix S q i j) := by
  have ht (i j : ι) : edgeMarginal P i j * Real.log (activityMatrix S q i j) =
      activeEdgeMarginal P i j * Real.log (S i j) +
        (if i = j then (1 - activityProbability P i) * Real.log (q i) else 0) := by
    by_cases h : i = j
    · subst j
      simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq, hdiag,
        zero_add, activeEdgeMarginal_diagonal, zero_mul, if_true, activityProbability]
      ring
    · simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero,
        activeEdgeMarginal, if_neg h, add_zero]
  simp_rw [ht, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem activeActivityEnergy_add_entropy (S : Profile ι) (q : ι → ℝ)
    (P : FiniteLaw (Equiv.Perm ι)) :
    activeActivityEnergy S q P + activeEdgeEntropy (activeEdgeMarginal P) =
      edgeVariationalFunctional S q (activeEdgeMarginal P) := by
  simp only [activeActivityEnergy, edgeVariationalFunctional, activeEdgeMarginal_row_sum]

theorem activity_gibbs_log_permanent_active_energy (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hdiag : ∀ i, S i i = 0) :
    Real.log (Matrix.permanent (activityMatrix S q)) =
      activeActivityEnergy S q (activityGibbsLaw S q hS hq) + (activityGibbsLaw S q hS hq).entropy := by
  rw [activeActivityEnergy_eq_edge_energy S q hdiag]
  exact log_permanent_eq_edge_energy_add_entropy (activityMatrix S q)
    (activityMatrix_nonneg S q hS (fun i => (hq i).le)) (activity_permanent_pos S q hS hq)

theorem reveal_active_edge_admissible [Nonempty ι] (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (r : RandomRevealRecord ι m) :
    AdmissibleEdgeProfile S
      (activeEdgeMarginal (randomRevealPosterior (activityGibbsLaw S q hS hq) bits m r)) where
  nonneg := activeEdgeMarginal_nonneg _
  balanced := activeEdgeMarginal_balanced _
  row_le_one := fun i => by rw [activeEdgeMarginal_row_sum]; exact (activityProbability_mem_unit _ i).2
  supported := by
    intro i j hij
    by_cases he : i = j
    · subst j
      exact activeEdgeMarginal_diagonal _ i
    · rw [activeEdgeMarginal, if_neg he]
      apply randomRevealPosterior_gibbs_edge_zero (activityMatrix S q)
        (activityMatrix_nonneg S q hS (fun i => (hq i).le)) (activity_permanent_pos S q hS hq)
      simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ he, add_zero, hij]

theorem randomRevealAverage_active_energy [Nonempty ι] (S : Profile ι) (q : ι → ℝ)
    (hdiag : ∀ i, S i i = 0) (P : FiniteLaw (Equiv.Perm ι))
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (hm : 0 < m) :
    randomRevealAverage P bits m hm (activeActivityEnergy S q) = activeActivityEnergy S q P := by
  change randomRevealAverage P bits m hm (fun Q => activeActivityEnergy S q Q) = _
  simp_rw [activeActivityEnergy_eq_edge_energy S q hdiag]
  exact randomRevealAverage_edge_energy P bits m hm (fun i j => Real.log (activityMatrix S q i j))

end EllipticLaw.Section4
