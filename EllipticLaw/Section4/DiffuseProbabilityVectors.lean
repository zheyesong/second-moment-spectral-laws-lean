module

public import EllipticLaw.Section4.RelativeEntropyScalarBounds

/-! # Relative entropy forces small reference coordinates to be diffuse -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

theorem FiniteLaw.diffuse_coordinate_sq_sum_bound (P Q : FiniteLaw ι) (I : Finset ι)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hsmall : ∀ i ∈ I, Q.mass i ≤ ε)
    (hsupport : ∀ i, Q.mass i = 0 → P.mass i = 0) :
    (∑ i ∈ I, (P.mass i) ^ 2) ≤ Real.sqrt ε +
      2 * (P.relativeEntropy Q + Real.exp (-1)) / Real.log (1 / ε) := by
  classical
  let R : ι → ℝ := fun i => Real.sqrt ε * P.mass i +
    (2 / Real.log (1 / ε)) * (P.mass i * Real.log (P.mass i / Q.mass i) + Q.mass i * Real.exp (-1))
  have hR (i : ι) : 0 ≤ R i := by
    have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (P.nonneg i))
      (mul_nonneg (div_nonneg (by norm_num) hL.le)
        (relative_entropy_term_shift_nonneg (P.nonneg i) (Q.nonneg i) (hsupport i)))
  have hh : (∑ i ∈ I, (P.mass i) ^ 2) ≤ ∑ i ∈ I, R i := by
    apply Finset.sum_le_sum
    intro i hi
    exact diffuse_probability_square_bound hε hε1 (P.nonneg i) (P.mass_le_one i)
      (Q.nonneg i) (hsmall i hi) (hsupport i)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := R) (Finset.subset_univ I)
    (fun i _ _ => hR i)
  apply (hh.trans hs).trans_eq
  dsimp only [R]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.total, mul_one,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Q.total, one_mul]
  unfold FiniteLaw.relativeEntropy
  ring

end EllipticLaw.Section4
