module

public import EllipticLaw.Section4.WeightedPairCycleBound

/-! # Uniform subexponential component growth from fixed integer moments -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem weighted_pair_cycle_uniform_small {K C₀ Q : ℝ} (hK : 3 ≤ K)
    (hC : 0 ≤ C₀) (hQ : 0 ≤ Q) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (T k : Profile (Fin n)) (hT : ∀ i j, 0 ≤ T i j) (hZ : 0 < Matrix.permanent T),
      (∀ i, ∑ j, T i j ≤ 1) → (∀ j, ∑ i, T i j ≤ 2) →
      (∀ i j, 1 ≤ k i j) → (∀ i j, k i j ≤ K) →
      (∀ i j, i ≠ j → T i j ≤ δ) →
      ((∑ i, ∑ j, (k i j - 1) * T i j ^ 2) ≤ C₀ * n * δ) →
      (-Real.log (Matrix.permanent T) ≤ Q * n) →
      0 ≤ Real.log (pairCycleExpectation T hT hZ k) / n ∧
      Real.log (pairCycleExpectation T hT hZ k) / n < η := by
  intro η hη
  let A := Real.log 3 + 2 * Q
  have hA : 0 ≤ A := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A / η + 1)
  have hBase : 0 ≤ 2 * A / η := div_nonneg (by linarith) hη.le
  have hm1 : (1 : ℝ) < m := by linarith
  have hmr : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hmNat : 0 < m := by exact_mod_cast hmr
  have hFirst : A / (m : ℝ) < η / 2 := by
    apply (div_lt_iff₀ hmr).mpr
    have hh := (div_lt_iff₀ hη).mp (show 2 * A / η < (m : ℝ) by linarith)
    nlinarith
  let D := K ^ m * (C₀ + 2 * 2 ^ m) / (m : ℝ)
  have hK0 : 0 ≤ K := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let δ := η / (4 * (D + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hSecond : D * δ < η / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (D + 1))).mpr
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro n hn T k hT hZ hrow hcol hk hkK hoff hShared hLower
  have hNr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := weighted_pair_cycle_normalized_bound T k hT (by simpa using hn) hZ hrow hcol hk hK hkK hδ.le hoff
    (by simpa only [Fintype.card_fin] using hShared) hmNat hmNat
  simp only [Fintype.card_fin] at hh
  refine ⟨hh.1, ?_⟩
  have hPressure : -2 * Real.log (Matrix.permanent T) / (n : ℝ) ≤ 2 * Q := by
    apply (div_le_iff₀ hNr).mpr
    nlinarith
  calc
    _ ≤ Real.log 3 / (m : ℝ) + (-2 * Real.log (Matrix.permanent T) / (n : ℝ)) / m +
        K ^ m * (C₀ + 2 * 2 ^ m) * δ / m := hh.2
    _ ≤ Real.log 3 / (m : ℝ) + (2 * Q) / m + K ^ m * (C₀ + 2 * 2 ^ m) * δ / m := by
      exact add_le_add (add_le_add (le_refl _) (div_le_div_of_nonneg_right hPressure hmr.le)) (le_refl _)
    _ = A / (m : ℝ) + D * δ := by dsimp [A, D]; ring
    _ < η := by linarith

end EllipticLaw.Section4
