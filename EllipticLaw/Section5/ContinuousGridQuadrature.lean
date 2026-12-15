module

public import EllipticLaw.Section5.MonotoneQuadrature
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform left-grid quadrature for continuous functions on the unit interval -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Interval
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem continuous_grid_quadrature_error (f : ℝ → ℝ) (hf : Continuous f)
    {N : ℕ} (hN : 0 < N) {δ ε : ℝ}
    (hMod : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, dist x y < δ → ‖f x - f y‖ ≤ ε)
    (hMesh : 1 / (N : ℝ) < δ) :
    |((∑ j ∈ Finset.range N, f ((j : ℝ) / N)) / N) - ∫ x in (0 : ℝ)..1, f x| ≤ ε := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun j => j / (N : ℝ)
  have hStep (j : ℕ) : a (j + 1) - a j = 1 / (N : ℝ) := by dsimp [a]; push_cast; ring
  have hCell (j : ℕ) (hj : j < N) :
      |(a (j + 1) - a j) * f (a j) - ∫ x in a j..a (j + 1), f x| ≤
        (1 / (N : ℝ)) * ε := by
    have hab : a j ≤ a (j + 1) := by rw [← sub_nonneg, hStep]; positivity
    have hx : a j ∈ Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [a]; positivity
      · dsimp [a]; exact (div_le_one hNR).mpr (by exact_mod_cast hj.le)
    have hPoint (r : ℝ) (hr : r ∈ Ι (a j) (a (j + 1))) : ‖f r - f (a j)‖ ≤ ε := by
      rw [uIoc_of_le hab] at hr
      have hr1 : r ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact hx.1.trans hr.1.le
        · apply hr.2.trans
          dsimp [a]
          apply (div_le_one hNR).mpr
          exact_mod_cast Nat.succ_le_of_lt hj
      have hDist : dist r (a j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
        have hle : r - a j ≤ 1 / (N : ℝ) := by linarith [hr.2, hStep j]
        exact hle.trans_lt hMesh
      exact hMod r hr1 (a j) hx hDist
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab), hStep] at h
    simpa only [abs_sub_comm, hStep, mul_comm] using h
  have hTotal : |(∑ j ∈ Finset.range N, (a (j + 1) - a j) * f (a j)) -
      ∫ x in a 0..a N, f x| ≤ ε := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _),
      ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (1 / (N : ℝ)) * ε :=
        Finset.sum_le_sum (fun j hj => hCell j (Finset.mem_range.mp hj))
      _ = ε := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := div_self hNR.ne'
  simp_rw [hStep] at hTotal
  rw [ha0, haN, ← Finset.mul_sum] at hTotal
  simpa only [a, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hTotal

theorem continuous_grid_average_tendsto (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (∑ j : Fin (n + 1), f (j.val / (n + 1 : ℝ))) / (n + 1 : ℝ))
      atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hUC := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) (by positivity)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)] with n hn
  have h := continuous_grid_quadrature_error f hf (Nat.succ_pos n)
    (fun x hx y hy hxy => (by simpa only [Real.norm_eq_abs, Real.dist_eq] using
      (hNear x hx y hy hxy).le)) (by simpa only [Nat.cast_succ] using hn)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [Nat.cast_succ] at h
  rw [Real.dist_eq]
  linarith

end EllipticLaw.Section5
