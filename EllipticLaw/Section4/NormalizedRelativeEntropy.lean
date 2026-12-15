module

public import EllipticLaw.Section4.FiniteRelativeEntropy

/-! # Relative entropy against a normalized weight vector -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [Fintype α]

theorem FiniteLaw.relativeEntropy_normalizedWeightLaw (P : FiniteLaw α) (W : α → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hZ : 0 < weightTotal W)
    (hsupport : ∀ a, W a = 0 → P.mass a = 0) :
    P.relativeEntropy (normalizedWeightLaw W hW hZ) =
      Real.log (weightTotal W) - (∑ a, P.mass a * Real.log (W a)) - P.entropy := by
  let Q := normalizedWeightLaw W hW hZ
  have hPQ : ∀ a, Q.mass a = 0 → P.mass a = 0 := by
    intro a ha
    change W a / weightTotal W = 0 at ha
    exact hsupport a ((div_eq_zero_iff).mp ha |>.resolve_right hZ.ne')
  have ht (a : α) : P.mass a * Real.log (Q.mass a) =
      P.mass a * Real.log (W a) - P.mass a * Real.log (weightTotal W) := by
    by_cases hp : P.mass a = 0
    · simp only [hp, zero_mul, sub_self]
    · have hw : W a ≠ 0 := fun hw => hp (hsupport a hw)
      change P.mass a * Real.log (W a / weightTotal W) = _
      rw [Real.log_div hw hZ.ne']
      ring
  change P.relativeEntropy Q = _
  rw [P.relativeEntropy_eq Q hPQ]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
  ring

end EllipticLaw.Section4
