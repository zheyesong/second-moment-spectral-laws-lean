module

public import EllipticLaw.Section4.PhaseLocalSquare

/-! # Continuous coefficient bounds as the diagonal and matrix entries vary -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phasePolynomial_coeff_data_continuous (w : PermutationPhases ι) (k : ℕ) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => (phasePolynomial w p.1 p.2).coeff k) := by
  apply phasePolynomial_coeff_continuous (fun _ => w) Prod.fst Prod.snd
  · intro σ; exact continuous_const
  · intro i; fun_prop
  · intro i j; fun_prop

theorem phaseRootRadius_data_continuous (w : PermutationPhases ι) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => phaseRootRadius w p.1 p.2) := by
  unfold phaseRootRadius
  apply continuous_const.add
  apply continuous_finset_sum
  intro k hk
  exact (phasePolynomial_coeff_data_continuous w k).norm

theorem phasePolynomial_eval_data_continuous (w : PermutationPhases ι) (z : ℂ) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ => (phasePolynomial w p.1 p.2).eval z) := by
  simp_rw [phasePolynomial_eval]
  unfold phaseSum shiftedMatrix
  apply continuous_finset_sum
  intro σ _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro i _
  change Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ =>
    (if i = σ i then z else 0) - (if i = σ i then p.1 i else 0) - p.2 i (σ i))
  split_ifs <;> fun_prop

end EllipticLaw.Section4
