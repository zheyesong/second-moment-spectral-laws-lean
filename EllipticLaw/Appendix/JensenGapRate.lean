module

public import EllipticLaw.Basic

/-! # The normalized square-root and linear moment-ratio rate in (3.10) -/

@[expose] public section

noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem normalized_jensen_gap_rate (c L B : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ N r gap : ℝ, 1 ≤ N → 0 ≤ r →
      gap ≤ L + Real.sqrt (N * ((N * r + B) / c)) + (N * r + B) / c →
      gap / N ≤ K * (Real.sqrt r + r + 1 / Real.sqrt N) := by
  let k₁ := 1 / Real.sqrt c
  let k₂ := 1 / c
  let k₃ := L + B / c + Real.sqrt (B / c)
  have hk1 : 0 ≤ k₁ := by dsimp [k₁]; positivity
  have hk2 : 0 ≤ k₂ := by dsimp [k₂]; positivity
  have hk3 : 0 ≤ k₃ := by dsimp [k₃]; positivity
  let K := k₁ + k₂ + k₃ + 1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro N r gap hN hr hb
  have hN0 : 0 < N := by linarith
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hsN2 := Real.sq_sqrt hN0.le
  let a := Real.sqrt (r / c)
  let b := Real.sqrt (B / c)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = r / c := Real.sq_sqrt (div_nonneg hr hc.le)
  have hb2 : b ^ 2 = B / c := Real.sq_sqrt (div_nonneg hB hc.le)
  have hroot : Real.sqrt (N * ((N * r + B) / c)) ≤ a * N + b * Real.sqrt N := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      N * ((N * r + B) / c) = N ^ 2 * (r / c) + (B / c) * N := by ring
      _ = (a * N) ^ 2 + (b * Real.sqrt N) ^ 2 := by rw [mul_pow, mul_pow, ha2, hb2, hsN2]; ring
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha0 hN0.le) (mul_nonneg hb0 hsN.le)]
  have ha : a = k₁ * Real.sqrt r := by
    dsimp only [a, k₁]
    rw [Real.sqrt_div hr]
    ring
  have hsmall : L + B / c ≤ (L + B / c) * Real.sqrt N := by
    have hh := mul_le_mul_of_nonneg_left hsN1 (show 0 ≤ L + B / c by positivity)
    simpa only [mul_one] using hh
  have hbound : gap ≤ (k₁ * Real.sqrt r + k₂ * r) * N + k₃ * Real.sqrt N := by
    rw [ha] at hroot
    calc
      gap ≤ L + Real.sqrt (N * ((N * r + B) / c)) + (N * r + B) / c := hb
      _ ≤ L + (k₁ * Real.sqrt r * N + b * Real.sqrt N) + (N * r + B) / c := by gcongr
      _ = (k₁ * Real.sqrt r + k₂ * r) * N + (L + B / c) + b * Real.sqrt N := by dsimp only [k₂]; ring
      _ ≤ (k₁ * Real.sqrt r + k₂ * r) * N + (L + B / c) * Real.sqrt N + b * Real.sqrt N := by gcongr
      _ = _ := by dsimp only [k₃, b]; ring
  have hdiv : gap / N ≤ k₁ * Real.sqrt r + k₂ * r + k₃ / Real.sqrt N := by
    apply (div_le_iff₀ hN0).mpr
    apply hbound.trans_eq
    have he : k₃ / Real.sqrt N * N = k₃ * Real.sqrt N := by
      calc k₃ / Real.sqrt N * N = k₃ / Real.sqrt N * (Real.sqrt N) ^ 2 := by rw [hsN2]
           _ = _ := by field_simp [hsN.ne']
    simp only [add_mul, he]
  have hK1 : k₁ ≤ K := by dsimp [K]; linarith
  have hK2 : k₂ ≤ K := by dsimp [K]; linarith
  have hK3 : k₃ ≤ K := by dsimp [K]; linarith
  have h1 := mul_le_mul_of_nonneg_right hK1 (Real.sqrt_nonneg r)
  have h2 := mul_le_mul_of_nonneg_right hK2 hr
  have h3 := div_le_div_of_nonneg_right hK3 hsN.le
  calc gap / N ≤ k₁ * Real.sqrt r + k₂ * r + k₃ / Real.sqrt N := hdiv
       _ ≤ K * Real.sqrt r + K * r + K / Real.sqrt N := add_le_add (add_le_add h1 h2) h3
       _ = _ := by ring

end EllipticLaw
