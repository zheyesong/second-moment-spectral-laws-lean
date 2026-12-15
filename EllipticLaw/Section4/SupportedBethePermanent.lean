module

public import EllipticLaw.Section4.BipartiteEntropySeed
public import EllipticLaw.Section4.BipartitePartitionPermanent

/-! # The supported Bethe lower bound for the permanent

The proof starts from weighted AM–GM, uses exact bipartite monomer correlations,
and contracts every selector pair. All finite ingredients are proved locally.
The zero-entry convention is Real.log 0 = 0, with the trial supported by A.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supported_bethe_permanent_exp_lower (A Q : Profile ι)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hRow : ∀ i, ∑ j, Q i j = 1) (hCol : ∀ j, ∑ i, Q i j = 1)
    (hSupport : ∀ i j, A i j = 0 → Q i j = 0) :
    Real.exp (permanentEntropyFunctional A Q) ≤ Matrix.permanent A := by
  let oldDec : DecidableEq ι := inferInstance
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h := permanentEntropy_le_bipartite_partition A Q hA hQ hSupport hRow hCol
  rw [bipartite_monomer_partition_eq_permanent] at h
  have hDec : (fun a b : ι => LinearOrder.toDecidableEq a b) = oldDec := Subsingleton.elim _ _
  have hPerm := congrArg (fun d : DecidableEq ι => @Matrix.permanent ι d _ ℝ _ A) hDec
  exact h.trans_eq hPerm

/-- The full supported Bethe permanent inequality, including nonsymmetric trials,
zero matrix entries, and boundary trial masses. -/
theorem supported_bethe_permanent_lower (A Q : Profile ι)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hRow : ∀ i, ∑ j, Q i j = 1) (hCol : ∀ j, ∑ i, Q i j = 1)
    (hSupport : ∀ i j, A i j = 0 → Q i j = 0) :
    permanentEntropyFunctional A Q ≤ Real.log (Matrix.permanent A) := by
  have h := Real.log_le_log (Real.exp_pos _)
    (supported_bethe_permanent_exp_lower A Q hA hQ hRow hCol hSupport)
  rwa [Real.log_exp] at h

theorem permanent_pos_of_supported_doublyStochastic_trial (A Q : Profile ι)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hRow : ∀ i, ∑ j, Q i j = 1) (hCol : ∀ j, ∑ i, Q i j = 1)
    (hSupport : ∀ i j, A i j = 0 → Q i j = 0) : 0 < Matrix.permanent A :=
  (Real.exp_pos _).trans_le (supported_bethe_permanent_exp_lower A Q hA hQ hRow hCol hSupport)

end EllipticLaw.Section4
