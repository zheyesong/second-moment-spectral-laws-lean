module

public import EllipticLaw.Section4.FiniteLawMaps
public import EllipticLaw.Appendix.EntropyGap

/-! # Supported finite relative entropy and the reference-weight entropy bound -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [Fintype α]

def FiniteLaw.relativeEntropy (P Q : FiniteLaw α) : ℝ :=
  ∑ a, P.mass a * Real.log (P.mass a / Q.mass a)

theorem FiniteLaw.relativeEntropy_nonneg (P Q : FiniteLaw α)
    (hsupport : ∀ a, Q.mass a = 0 → P.mass a = 0) : 0 ≤ P.relativeEntropy Q := by
  have ht (a : α) : P.mass a - Q.mass a ≤ P.mass a * Real.log (P.mass a / Q.mass a) := by
    by_cases hq : Q.mass a = 0
    · simp [hq, hsupport a hq]
    · have hh := entropyGap_nonneg (P.nonneg a) (lt_of_le_of_ne (Q.nonneg a) (Ne.symm hq))
      unfold entropyGap at hh
      linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ht a)
  simpa only [FiniteLaw.relativeEntropy, Finset.sum_sub_distrib, Q.total, P.total, sub_self] using hh

theorem FiniteLaw.relativeEntropy_eq (P Q : FiniteLaw α)
    (hsupport : ∀ a, Q.mass a = 0 → P.mass a = 0) :
    P.relativeEntropy Q = -P.entropy - ∑ a, P.mass a * Real.log (Q.mass a) := by
  have ht (a : α) : P.mass a * Real.log (P.mass a / Q.mass a) =
      P.mass a * Real.log (P.mass a) - P.mass a * Real.log (Q.mass a) := by
    by_cases hp : P.mass a = 0
    · simp [hp]
    · have hq : Q.mass a ≠ 0 := fun hq => hp (hsupport a hq)
      rw [Real.log_div hp hq]
      ring
  simp only [FiniteLaw.relativeEntropy, ht, Finset.sum_sub_distrib, FiniteLaw.entropy, neg_neg]

theorem FiniteLaw.entropy_le_crossEntropy (P Q : FiniteLaw α)
    (hsupport : ∀ a, Q.mass a = 0 → P.mass a = 0) :
    P.entropy ≤ -∑ a, P.mass a * Real.log (Q.mass a) := by
  have hh := P.relativeEntropy_nonneg Q hsupport
  rw [P.relativeEntropy_eq Q hsupport] at hh
  linarith

theorem FiniteLaw.entropy_le_log_weightTotal (P : FiniteLaw α) (W : α → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hZ : 0 < weightTotal W)
    (hsupport : ∀ a, W a = 0 → P.mass a = 0) :
    P.entropy ≤ Real.log (weightTotal W) - ∑ a, P.mass a * Real.log (W a) := by
  let Q := normalizedWeightLaw W hW hZ
  have hPQ : ∀ a, Q.mass a = 0 → P.mass a = 0 := by
    intro a ha
    change W a / weightTotal W = 0 at ha
    have hw : W a = 0 := (div_eq_zero_iff).mp ha |>.resolve_right hZ.ne'
    exact hsupport a hw
  have ht (a : α) : P.mass a * Real.log (Q.mass a) =
      P.mass a * Real.log (W a) - P.mass a * Real.log (weightTotal W) := by
    by_cases hp : P.mass a = 0
    · simp only [hp, zero_mul, sub_self]
    · have hw : W a ≠ 0 := fun hw => hp (hsupport a hw)
      change P.mass a * Real.log (W a / weightTotal W) = _
      rw [Real.log_div hw hZ.ne']
      ring
  have hh := P.entropy_le_crossEntropy Q hPQ
  simp_rw [ht] at hh
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul] at hh
  linarith

theorem FiniteLaw.exists_mass_pos (P : FiniteLaw α) : ∃ a, 0 < P.mass a := by
  by_contra! h
  have hh := Finset.sum_nonpos (s := Finset.univ) (fun a _ => h a)
  rw [P.total] at hh
  norm_num at hh

theorem FiniteLaw.card_pos (P : FiniteLaw α) : 0 < Fintype.card α := by
  obtain ⟨a, _⟩ := P.exists_mass_pos
  letI : Nonempty α := ⟨a⟩
  exact Fintype.card_pos

theorem FiniteLaw.entropy_le_log_card (P : FiniteLaw α) : P.entropy ≤ Real.log (Fintype.card α) := by
  have hZ : 0 < weightTotal (fun _ : α => (1 : ℝ)) := by
    simpa only [weightTotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      (Nat.cast_pos.mpr P.card_pos : (0 : ℝ) < Fintype.card α)
  simpa only [weightTotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Real.log_one, mul_zero, Finset.sum_const_zero, sub_zero] using
    P.entropy_le_log_weightTotal (fun _ => 1) (fun _ => zero_le_one) hZ (fun _ h => by norm_num at h)

end EllipticLaw.Section4
