module

public import EllipticLaw.Section4.PairMultiplierIdentity

/-! # A finite high-moment bound for the actual weighted permutation pair

The cycle cutoff and the integer moment are free parameters. Keeping these
parameters fixed before taking a diffuse-profile limit avoids choosing
epsilon-dependent real exponents and integer cutoffs.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairCycleExpectation (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (k : Profile ι) : ℝ :=
  ∑ p, (permutationPairLaw T hT hZ).mass p * fullPairMultiplier k p

theorem pairCycleExpectation_one_le (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hk : ∀ i j, 1 ≤ k i j) :
    1 ≤ pairCycleExpectation T hT hZ k :=
  FiniteLaw.one_le_mean _ _ (fullPairMultiplier_one_le k hk)

theorem weighted_pair_cycle_log_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hZ : 0 < Matrix.permanent T) (hrow : ∀ i, ∑ j, T i j ≤ 1)
    (hk : ∀ i j, 1 ≤ k i j) {K : ℝ} (hK : 3 ≤ K) (hkK : ∀ i j, k i j ≤ K)
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    Real.log (pairCycleExpectation T hT hZ k) ≤
      Fintype.card ι * Real.log 3 / (L : ℝ) +
      (-2 * Real.log (Matrix.permanent T) + K ^ m *
        ((∑ i, ∑ j, (k i j - 1) * T i j ^ 2) +
          ∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c)) / m := by
  let P := permutationPairLaw T hT hZ
  let W := truncatedPairMultiplier k L
  let A := (Fintype.card ι : ℝ) * Real.log 3 / (L : ℝ)
  have hW := truncatedPairMultiplier_one_le k hk L
  have hEW : 0 < ∑ p, P.mass p * W p := lt_of_lt_of_le zero_lt_one (P.one_le_mean W hW)
  have hEF : 0 < pairCycleExpectation T hT hZ k :=
    lt_of_lt_of_le zero_lt_one (pairCycleExpectation_one_le T k hT hZ hk)
  have hMean : pairCycleExpectation T hT hZ k ≤ Real.exp A * ∑ p, P.mass p * W p := by
    calc
      _ ≤ ∑ p, P.mass p * (Real.exp A * W p) :=
        Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (fullPairMultiplier_le_long_exp k hk p hL) (P.nonneg p))
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
  have hh := Real.log_le_log hEF hMean
  rw [Real.log_mul (Real.exp_ne_zero _) hEW.ne', Real.log_exp] at hh
  have hMoment := truncated_pair_multiplier_power_bound T k hT hZ hrow hk hK hkK L m
  have hLog := P.log_mean_le_of_power_bound W hW hm hZ hMoment
  exact hh.trans (add_le_add (le_refl A) hLog)

theorem weighted_pair_cycle_normalized_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hN : 0 < Fintype.card ι) (hZ : 0 < Matrix.permanent T)
    (hrow : ∀ i, ∑ j, T i j ≤ 1) (hcol : ∀ j, ∑ i, T i j ≤ 2)
    (hk : ∀ i j, 1 ≤ k i j) {K C₀ ε : ℝ} (hK : 3 ≤ K) (hkK : ∀ i j, k i j ≤ K)
    (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → T i j ≤ ε)
    (hShared : (∑ i, ∑ j, (k i j - 1) * T i j ^ 2) ≤ C₀ * Fintype.card ι * ε)
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    0 ≤ Real.log (pairCycleExpectation T hT hZ k) / Fintype.card ι ∧
    Real.log (pairCycleExpectation T hT hZ k) / Fintype.card ι ≤
      Real.log 3 / (L : ℝ) + (-2 * Real.log (Matrix.permanent T) / Fintype.card ι) / m +
        K ^ m * (C₀ + 2 * 2 ^ L) * ε / m := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨div_nonneg (Real.log_nonneg (pairCycleExpectation_one_le T k hT hZ hk)) hNr.le, ?_⟩
  have hh := weighted_pair_cycle_log_bound T k hT hZ hrow hk hK hkK hL hm
  have hCycles := short_alternating_cycle_activity_bound T hT hrow hcol hε hoff L
  have hAct := add_le_add hShared hCycles
  have hScaled := mul_le_mul_of_nonneg_left hAct (pow_nonneg (show 0 ≤ K by linarith) m)
  have hUpper := hh.trans (add_le_add
    (le_refl ((Fintype.card ι : ℝ) * Real.log 3 / (L : ℝ)))
    (div_le_div_of_nonneg_right (add_le_add (le_refl (-2 * Real.log (Matrix.permanent T))) hScaled) hmr.le))
  have hDiv := div_le_div_of_nonneg_right hUpper hNr.le
  convert hDiv using 1 <;> field_simp <;> ring

end EllipticLaw.Section4
