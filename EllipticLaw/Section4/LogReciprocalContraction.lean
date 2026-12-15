module

public import EllipticLaw.Section4.DampedLogSum

/-! # The logarithmic reciprocal update is nonexpansive in its two arguments -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

theorem weightedExpSum_ratio_bound (w a b : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {d : ℝ} (hab : ∀ j, a j ≤ b j + d) :
    (∑ j, w j * Real.exp (a j)) ≤ Real.exp d * ∑ j, w j * Real.exp (b j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hab j)) (hw j)
  rw [Real.exp_add] at hh
  nlinarith

theorem logWeightedExpSum_lipschitz (w a b : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : 0 < ∑ j, w j * Real.exp (a j)) (hb : 0 < ∑ j, w j * Real.exp (b j))
    {d : ℝ} (hab : ∀ j, |a j - b j| ≤ d) :
    |Real.log (∑ j, w j * Real.exp (a j)) - Real.log (∑ j, w j * Real.exp (b j))| ≤ d := by
  have hAB := weightedExpSum_ratio_bound w a b hw (fun j => by have hh := (abs_le.mp (hab j)).2; linarith)
  have hBA := weightedExpSum_ratio_bound w b a hw (fun j => by have hh := (abs_le.mp (hab j)).1; linarith)
  have hlogAB := Real.log_le_log ha hAB
  have hlogBA := Real.log_le_log hb hBA
  rw [Real.log_mul (Real.exp_pos d).ne' hb.ne', Real.log_exp] at hlogAB
  rw [Real.log_mul (Real.exp_pos d).ne' ha.ne', Real.log_exp] at hlogBA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def logReciprocalUpdate (q a b : ℝ) : ℝ := -Real.log (Real.exp a + q * Real.exp (-b))

theorem logReciprocalUpdate_lipschitz {q a b a' b' d : ℝ} (hq : 0 ≤ q)
    (ha : |a - a'| ≤ d) (hb : |b - b'| ≤ d) :
    |logReciprocalUpdate q a b - logReciprocalUpdate q a' b'| ≤ d := by
  let w : Bool → ℝ := fun c => if c then q else 1
  let x : Bool → ℝ := fun c => if c then -b else a
  let y : Bool → ℝ := fun c => if c then -b' else a'
  have hw (c : Bool) : 0 ≤ w c := by cases c <;> simp only [w, Bool.false_eq_true, if_false, if_true]; exact zero_le_one; exact hq
  have hx : (∑ c, w c * Real.exp (x c)) = Real.exp a + q * Real.exp (-b) := by
    simp only [Fintype.sum_bool, w, x, if_true, Bool.false_eq_true, if_false, one_mul]
    ring
  have hy : (∑ c, w c * Real.exp (y c)) = Real.exp a' + q * Real.exp (-b') := by
    simp only [Fintype.sum_bool, w, y, if_true, Bool.false_eq_true, if_false, one_mul]
    ring
  have hp : 0 < ∑ c, w c * Real.exp (x c) := by rw [hx]; positivity
  have hp' : 0 < ∑ c, w c * Real.exp (y c) := by rw [hy]; positivity
  have hxy (c : Bool) : |x c - y c| ≤ d := by
    cases c
    · exact ha
    · change |-b - -b'| ≤ d
      simpa only [neg_sub_neg, abs_sub_comm] using hb
  have hh := logWeightedExpSum_lipschitz w x y hw hp hp' hxy
  rw [hx, hy] at hh
  have he : logReciprocalUpdate q a b - logReciprocalUpdate q a' b' =
      -(Real.log (Real.exp a + q * Real.exp (-b)) - Real.log (Real.exp a' + q * Real.exp (-b'))) := by
    unfold logReciprocalUpdate
    ring
  rw [he, abs_neg]
  exact hh

theorem exp_logReciprocalUpdate {q : ℝ} (hq : 0 ≤ q) (a b : ℝ) :
    Real.exp (logReciprocalUpdate q a b) = Real.exp b / (q + Real.exp a * Real.exp b) := by
  have hp : 0 < Real.exp a + q * Real.exp (-b) := by positivity
  rw [logReciprocalUpdate, Real.exp_neg, Real.exp_log hp, Real.exp_neg]
  field_simp
  <;> ring

theorem logReciprocalUpdate_le_neg_log {q g l η : ℝ} (hq : 0 ≤ q)
    (hg : 0 < g) (hl : 0 < l) (hη : 0 < η) (hηg : η ≤ g) :
    logReciprocalUpdate q (Real.log g) (Real.log l) ≤ -Real.log η := by
  unfold logReciprocalUpdate
  rw [Real.exp_log hg, Real.exp_neg, Real.exp_log hl]
  have hh := Real.log_le_log hη (hηg.trans (le_add_of_nonneg_right (mul_nonneg hq (inv_nonneg.mpr hl.le))))
  linarith

end EllipticLaw.Section4
