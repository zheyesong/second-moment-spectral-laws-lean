module

public import EllipticLaw.Section5.CyclePressureApproximation
public import EllipticLaw.Section5.MonotoneQuadrature

/-! # A bounded monotone extension of the quantile pressure integrand -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval unitInterval
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def unitClamp (p : ℝ) : ℝ := max 0 (min 1 p)

theorem unitClamp_mem (p : ℝ) : unitClamp p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem unitClamp_monotone : Monotone unitClamp :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem unitClamp_eq_of_mem {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : unitClamp p = p := by
  rw [unitClamp, min_eq_right hp.2, max_eq_right hp.1]

theorem clippedQuantileLog_eq_pressureKernel (t q : ℝ) :
    clippedQuantileLog t q = radialPressureKernel t q := by
  by_cases hq : 0 < q
  · simpa only [clippedQuantileLog, if_pos hq] using (radialPressureKernel_eq_max (t := t) hq).symm
  · rw [clippedQuantileLog, if_neg hq, radialPressureKernel_eq_self
      ((not_lt.mp hq).trans (Real.exp_pos t).le)]

def clampedQuantilePressure (Q : ℝ → ℝ) (t p : ℝ) : ℝ :=
  radialPressureKernel t (Q (unitClamp p))

theorem clampedQuantilePressure_monotone (Q : ℝ → ℝ)
    (hQ : MonotoneOn Q (Icc (0 : ℝ) 1)) (t : ℝ) :
    Monotone (clampedQuantilePressure Q t) := by
  intro p r hpr
  apply Real.log_le_log ((Real.exp_pos t).trans_le (le_max_left _ _))
  exact max_le_max le_rfl (hQ (unitClamp_mem _) (unitClamp_mem _) (unitClamp_monotone hpr))

theorem clampedQuantilePressure_eq (Q : ℝ → ℝ) (t : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    clampedQuantilePressure Q t p = clippedQuantileLog t (Q p) := by
  rw [clampedQuantilePressure, unitClamp_eq_of_mem hp, clippedQuantileLog_eq_pressureKernel]

theorem clampedQuantilePressure_variation (Q : ℝ → ℝ)
    (hQ1 : ∀ p ∈ Icc (0 : ℝ) 1, Q p ≤ 1) (t : ℝ) :
    clampedQuantilePressure Q t 1 - clampedQuantilePressure Q t 0 ≤ |t| := by
  have hlo := radialPressureKernel_ge_self t (Q (unitClamp 0))
  have hhi : clampedQuantilePressure Q t 1 ≤ max t 0 := by
    have hh := Real.log_le_log ((Real.exp_pos t).trans_le (le_max_left _ _))
      (max_le_max le_rfl (hQ1 _ (unitClamp_mem 1)))
    change radialPressureKernel t (Q (unitClamp 1)) ≤ radialPressureKernel t 1 at hh
    simpa only [clampedQuantilePressure,
      radialPressureKernel_eq_max (by norm_num : (0 : ℝ) < 1), Real.log_one] using hh
  have hmax : max t 0 ≤ t + |t| := max_le (by linarith [abs_nonneg t]) (by linarith [neg_abs_le t])
  change t ≤ clampedQuantilePressure Q t 0 at hlo
  linarith

end EllipticLaw.Section5
