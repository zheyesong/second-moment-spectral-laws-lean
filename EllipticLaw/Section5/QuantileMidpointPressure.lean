module

public import EllipticLaw.Section5.ClampedQuantilePressure

/-! # Quantile midpoint quadrature for the actual target radial pressure -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Interval unitInterval
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} [NeZero m]

theorem cycle_midpoint_reverse (j : Fin m) :
    cycleMidpoint j = (((Fin.rev j).val : ℝ) + 1 / 2) / m := by
  have hj : j.val + 1 ≤ m := Nat.succ_le_of_lt j.isLt
  simp only [cycleMidpoint, Fin.val_rev, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  field_simp [show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne m)]
  <;> ring

theorem cycle_midpoint_quadrature_error (f : ℝ → ℝ) (hf : Monotone f) :
    |(∑ j : Fin m, f (cycleMidpoint j)) / m - ∫ p in (0 : ℝ)..1, f p| ≤
      (f 1 - f 0) / m := by
  have hSum : (∑ j : Fin m, f (cycleMidpoint j)) =
      ∑ j ∈ Finset.range m, f (((j : ℝ) + 1 / 2) / m) := by
    simp_rw [cycle_midpoint_reverse]
    calc
      _ = ∑ j : Fin m, f (((j.val : ℝ) + 1 / 2) / m) :=
        Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) (fun j => f (((j.val : ℝ) + 1 / 2) / m))
      _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => f (((j : ℝ) + 1 / 2) / m)) m
  rw [hSum]
  exact monotone_midpoint_quadrature_error f hf (Nat.pos_of_ne_zero (NeZero.ne m))

theorem quantile_midpoint_integral_error (Q : ℝ → ℝ)
    (hQ : MonotoneOn Q (Icc (0 : ℝ) 1))
    (hQ1 : ∀ p ∈ Icc (0 : ℝ) 1, Q p ≤ 1) (t : ℝ) :
    |(∑ j : Fin m, clippedQuantileLog t (Q (cycleMidpoint j))) / m -
      ∫ p in (0 : ℝ)..1, clampedQuantilePressure Q t p| ≤ |t| / m := by
  have hh := cycle_midpoint_quadrature_error (m := m) (clampedQuantilePressure Q t)
    (clampedQuantilePressure_monotone Q hQ t)
  have hSample (j : Fin m) : clampedQuantilePressure Q t (cycleMidpoint j) =
      clippedQuantileLog t (Q (cycleMidpoint j)) :=
    clampedQuantilePressure_eq Q t ⟨(cycleMidpoint_mem j).1.le, (cycleMidpoint_mem j).2.le⟩
  simp_rw [hSample] at hh
  exact hh.trans (div_le_div_of_nonneg_right (clampedQuantilePressure_variation Q hQ1 t)
    (Nat.cast_nonneg m))

theorem clamped_target_quantile_integral (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    (t : ℝ) :
    (∫ p in (0 : ℝ)..1, clampedQuantilePressure
      (radialQuantile (squaredRadiusDistribution (ν : Measure ℂ))) t p) = radialLogPressure ν t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc]
  have hFun : (fun p : I => clampedQuantilePressure
      (radialQuantile (squaredRadiusDistribution (ν : Measure ℂ))) t p.val) =
      fun p : I => radialPressureKernel t (unitRadialQuantile ν p) := by
    funext p
    rw [clampedQuantilePressure, unitClamp_eq_of_mem p.property]
    rfl
  rw [hFun, uniform_quantile_radial_pressure ν hBound hRatio t]

end EllipticLaw.Section5
