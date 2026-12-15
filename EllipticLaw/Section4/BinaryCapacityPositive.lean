module

public import EllipticLaw.Appendix.EntropyGap
public import EllipticLaw.Appendix.SubsetEntropy

/-! # The positive scalar binary-contraction inequality

This is the two-variable capacity step in the multiaffine pairing argument
of Anari and Oveis Gharan, arXiv:1702.02937, Section 4.1. We use an explicit
rank-one majorant and logarithmic entropy bounds.
-/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem binary_weighted_logsum_upper {q a d : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hd : 0 < d) :
    q * Real.log a + (1 - q) * Real.log d + binaryEntropy q ≤ Real.log (a + d) := by
  have hs : 0 < a + d := add_pos ha hd
  have h1 := entropyGap_nonneg hq0 (div_pos ha hs)
  have h2 := entropyGap_nonneg (by linarith : 0 ≤ 1 - q) (div_pos hd hs)
  rw [entropyGap_log_identity (div_pos ha hs), Real.log_div ha.ne' hs.ne'] at h1
  rw [entropyGap_log_identity (div_pos hd hs), Real.log_div hd.ne' hs.ne'] at h2
  have hfrac : a / (a + d) + d / (a + d) = 1 := by field_simp
  unfold binaryEntropy
  nlinarith

theorem exists_positive_rankOne_majorant {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hdet : b * c ≤ a * d) :
    ∃ b' c' : ℝ, 0 < b' ∧ 0 < c' ∧ b ≤ b' ∧ c ≤ c' ∧ b' * c' = a * d := by
  by_cases hbp : 0 < b
  · refine ⟨b, a * d / b, hbp, by positivity, le_rfl, ?_, ?_⟩
    · apply (le_div_iff₀ hbp).mpr
      nlinarith
    · field_simp
  · have hb0 : b = 0 := le_antisymm (le_of_not_gt hbp) hb
    refine ⟨a * d / (c + 1), c + 1, by positivity, by positivity, ?_, by linarith, ?_⟩
    · rw [hb0]
      positivity
    · field_simp

theorem rankOne_binary_capacity_contraction {a b c d q L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hRank : b * c = a * d)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp (L + q * (Real.log y + Real.log z)) ≤ a * y * z + b * y + c * z + d) :
    Real.exp (L - binaryEntropy q) ≤ a + d := by
  let r := 1 - q
  have hr : 0 < r := by dsimp only [r]; linarith
  let y := d * q / (b * r)
  let z := b * q / (a * r)
  have hy : 0 < y := by dsimp only [y]; positivity
  have hz : 0 < z := by dsimp only [z]; positivity
  have hcEq : c = a * d / b := (eq_div_iff hb.ne').mpr (by nlinarith)
  have hValue : a * y * z + b * y + c * z + d = d / r ^ 2 := by
    rw [hcEq]
    dsimp only [y, z, r]
    field_simp <;> ring
  have hLogY : Real.log y = Real.log d + Real.log q - (Real.log b + Real.log r) := by
    dsimp only [y]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hd.ne' hq0.ne',
      Real.log_mul hb.ne' hr.ne']
  have hLogZ : Real.log z = Real.log b + Real.log q - (Real.log a + Real.log r) := by
    dsimp only [z]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hb.ne' hq0.ne',
      Real.log_mul ha.ne' hr.ne']
  have hLog := Real.log_le_log (Real.exp_pos _) (hLower y hy z hz)
  rw [Real.log_exp, hValue, Real.log_div hd.ne' (pow_ne_zero 2 hr.ne'),
    Real.log_pow, hLogY, hLogZ] at hLog
  have hSum := binary_weighted_logsum_upper hq0.le hq1.le ha hd
  have hFinal : L - binaryEntropy q ≤ Real.log (a + d) := by
    dsimp only [r] at hLog
    unfold binaryEntropy at hSum ⊢
    norm_num at hLog
    linear_combination hLog + hSum
  calc
    _ ≤ Real.exp (Real.log (a + d)) := Real.exp_le_exp.mpr hFinal
    _ = _ := Real.exp_log (add_pos ha hd)

theorem positive_binary_capacity_contraction {a b c d q L : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hc : 0 ≤ c) (hdet : b * c ≤ a * d)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp (L + q * (Real.log y + Real.log z)) ≤ a * y * z + b * y + c * z + d) :
    Real.exp (L - binaryEntropy q) ≤ a + d := by
  obtain ⟨b', c', hb', hc', hbb', hcc', hRank⟩ := exists_positive_rankOne_majorant ha hd hb hc hdet
  apply rankOne_binary_capacity_contraction ha hb' hd hRank hq0 hq1
  intro y hy z hz
  exact (hLower y hy z hz).trans (by
    have h1 := mul_le_mul_of_nonneg_right hbb' hy.le
    have h2 := mul_le_mul_of_nonneg_right hcc' hz.le
    linarith)

end EllipticLaw.Section4
