module

public import EllipticLaw.Section5.WeightedPeriodicBandSequences
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Algebra.Ring.Periodic

/-! # Periodicity removes wraparound in the sampled band envelope -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Fin.NatCast
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem cyclic_sample_shift (b : ℝ → ℝ) (hPeriodic : Function.Periodic b 1)
    (n : ℕ) (i k : Fin (n + 1)) :
    sampledEnvelope b n (i + k) = b (i.val / (n + 1 : ℝ) + k.val / (n + 1 : ℝ)) := by
  unfold sampledEnvelope
  rw [Fin.val_add_eq_ite]
  by_cases hWrap : n + 1 ≤ i.val + k.val
  · rw [if_pos hWrap, Nat.cast_sub hWrap, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hN : (n + 1 : ℝ) ≠ 0 := by positivity
    have hEq : ((i.val : ℝ) + k.val - (n + 1)) / (n + 1) =
        (i.val / (n + 1 : ℝ) + k.val / (n + 1 : ℝ)) - 1 := by field_simp
    rw [hEq]
    exact hPeriodic.sub_eq _
  · rw [if_neg hWrap, Nat.cast_add]
    congr 1
    ring

theorem cycle_sample_point_bounds (n : ℕ) (i : Fin (n + 1)) :
    0 ≤ i.val / (n + 1 : ℝ) ∧ i.val / (n + 1 : ℝ) ≤ 1 := by
  constructor
  · positivity
  · apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    exact_mod_cast i.isLt.le

theorem continuous_periodic_band_envelope_near (b : ℝ → ℝ) (hContinuous : Continuous b)
    (hPeriodic : Function.Periodic b 1) (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j : Fin (n + 1), cyclicStepDistance n (j - i) ≤ W n →
      |sampledEnvelope b n j - sampledEnvelope b n i| < ε := by
  have hUC := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 2)).uniformContinuousOn_of_continuous
    hContinuous.continuousOn
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  filter_upwards [hSub.eventually (eventually_lt_nhds (lt_min hδ zero_lt_one))] with n hn
  have hRatioδ : (W n : ℝ) / (n + 1 : ℝ) < δ := hn.trans_le (min_le_left _ _)
  have hRatio1 : (W n : ℝ) / (n + 1 : ℝ) < 1 := hn.trans_le (min_le_right _ _)
  have hPositive (i j : Fin (n + 1)) (hStep : (j - i).val ≤ W n) :
      |sampledEnvelope b n j - sampledEnvelope b n i| < ε := by
    let k := j - i
    have hj : i + k = j := by dsimp [k]; abel
    have hKRatio : k.val / (n + 1 : ℝ) ≤ (W n : ℝ) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hStep) (by positivity)
    have hx := cycle_sample_point_bounds n i
    have hy : (i.val / (n + 1 : ℝ) + k.val / (n + 1 : ℝ)) ∈ Set.Icc (0 : ℝ) 2 := by
      constructor <;> nlinarith [div_nonneg (Nat.cast_nonneg k.val) (show (0 : ℝ) ≤ n + 1 by positivity)]
    have hDist : dist (i.val / (n + 1 : ℝ))
        (i.val / (n + 1 : ℝ) + k.val / (n + 1 : ℝ)) < δ := by
      rw [Real.dist_eq]
      have hEq : i.val / (n + 1 : ℝ) - (i.val / (n + 1 : ℝ) + k.val / (n + 1 : ℝ)) =
          -(k.val / (n + 1 : ℝ)) := by ring
      rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
      exact hKRatio.trans_lt hRatioδ
    have h := hNear _ ⟨hx.1, by linarith [hx.2]⟩ _ hy hDist
    rw [← cyclic_sample_shift b hPeriodic n i k, hj, Real.dist_eq, abs_sub_comm] at h
    exact h
  intro i j hBand
  rcases min_le_iff.mp hBand with h | h
  · exact hPositive i j h
  · have hNeg : (i - j).val ≤ W n := by simpa only [neg_sub] using h
    simpa only [abs_sub_comm] using hPositive j i hNeg

end EllipticLaw.Section5
