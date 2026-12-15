module

public import EllipticLaw.Section4.ReferenceSecondProfile

/-! # The scalar fourth-moment estimates on the reference diagonal -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def diagonalReferenceRatio (q s k : ℝ) : ℝ :=
  (q ^ 2 + 6 * q * s + k * s ^ 2) / (q + s) ^ 2

theorem diagonalReferenceRatio_one_le {q s k : ℝ} (hq : 0 < q) (hs : 0 ≤ s) (hk : 1 ≤ k) :
    1 ≤ diagonalReferenceRatio q s k := by
  apply (le_div_iff₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hq hs))).mpr
  nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) (sq_nonneg s), mul_nonneg hq.le hs]

theorem diagonalReferenceRatio_le {q s k K : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (hK : 3 ≤ K) (hkK : k ≤ K) : diagonalReferenceRatio q s k ≤ K := by
  apply (div_le_iff₀ (sq_pos_of_pos (add_pos_of_pos_of_nonneg hq hs))).mpr
  nlinarith [mul_nonneg (show 0 ≤ K - 1 by linarith) (sq_nonneg q),
    mul_nonneg (show 0 ≤ 2 * K - 6 by linarith) (mul_nonneg hq.le hs),
    mul_nonneg (sub_nonneg.mpr hkK) (sq_nonneg s)]

theorem diagonalReferenceRatio_excess_identity {q s M : ℝ} (hq : 0 < q)
    (hs : 0 ≤ s) (hM : 0 < M) (k : ℝ) :
    (diagonalReferenceRatio q s k - 1) * ((s + q) / (M + q)) ^ 2 =
      (4 * q * s + (k - 1) * s ^ 2) / (M + q) ^ 2 := by
  unfold diagonalReferenceRatio
  field_simp [(add_pos_of_pos_of_nonneg hq hs).ne', (add_pos hM hq).ne']
  ring

theorem diagonalReferenceRatio_excess_bound {q s M k ε : ℝ}
    (hq : 0 < q) (hs : 0 ≤ s) (hM : 0 < M) (hk : 1 ≤ k)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsε : s ≤ M * ε) :
    (diagonalReferenceRatio q s k - 1) * ((s + q) / (M + q)) ^ 2 ≤ k * ε := by
  rw [diagonalReferenceRatio_excess_identity hq hs hM k]
  apply (div_le_iff₀ (sq_pos_of_pos (add_pos hM hq))).mpr
  have hsM : s ≤ M := hsε.trans (by nlinarith)
  have hsmall : s ^ 2 ≤ ε * M ^ 2 := by
    have hh := mul_le_mul hsε hsM hs (mul_nonneg hM.le hε)
    nlinarith
  have hsq : M ^ 2 ≤ (M + q) ^ 2 := by nlinarith [mul_nonneg hM.le hq.le]
  have hsquare : s ^ 2 ≤ ε * (M + q) ^ 2 :=
    hsmall.trans (mul_le_mul_of_nonneg_left hsq hε)
  have hcross : 4 * q * s ≤ ε * (M + q) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hsε (show 0 ≤ 4 * q by positivity)
    nlinarith [mul_nonneg hε (sq_nonneg (M - q))]
  have hh := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ k - 1 by linarith)
  nlinarith

end EllipticLaw.Section4
