module

public import EllipticLaw.Section5.CyclePermanentExpansion
public import EllipticLaw.Section5.MidpointProductBounds

/-! # Equation (5.6) in falling-factorial form -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cycle_binomial_coefficient_eq_falling {β : Type*} [Fintype β]
    (L K : ℕ) :
    (Nat.choose (Fintype.card β) K : ℝ) ^ L * cyclePrincipalCoefficient (β := β) L K =
      ((Nat.descFactorial (Fintype.card β) K : ℝ) / (Fintype.card β : ℝ) ^ K) ^ L *
        ((Nat.factorial K : ℝ) / (Fintype.card β : ℝ) ^ K) := by
  have hDen : (Fintype.card β : ℝ) ^ ((L + 1) * K) =
      ((Fintype.card β : ℝ) ^ K) ^ L * (Fintype.card β : ℝ) ^ K := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [cyclePrincipalCoefficient, hDen, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, div_pow, mul_pow, pow_succ]
  ring

theorem weighted_cycle_permanent_expansion {β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty β] {L : ℕ} (c : Fin (L + 1)) (w : β → ℝ) (q : ℝ) :
    Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c w +
      Matrix.diagonal (fun _ => q)) =
    ∑ K : Fin (Fintype.card β + 1),
      q ^ ((L + 1) * (Fintype.card β - K.val)) *
        ((Nat.descFactorial (Fintype.card β) K.val : ℝ) /
          (Fintype.card β : ℝ) ^ K.val) ^ L *
        ((Nat.factorial K.val : ℝ) / (Fintype.card β : ℝ) ^ K.val) *
          elementarySubsetSum w K.val := by
  rw [weighted_cycle_permanent_expansion_binomial]
  apply Finset.sum_congr rfl
  intro K _
  rw [mul_assoc (_ ^ _), cycle_binomial_coefficient_eq_falling]
  ring

end EllipticLaw.Section5
