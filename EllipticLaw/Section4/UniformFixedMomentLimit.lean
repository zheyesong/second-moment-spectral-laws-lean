module

public import EllipticLaw.Section4.WeightedPairCycleLimit

/-! # Uniform limits from fixed integer-moment estimates -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniform_small_of_fixed_moment_bounds {Θ : ℕ → Type*}
    (F : (n : ℕ) → Θ n → ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0))
    {A : ℝ} (hA : 0 ≤ A) (D : ℕ → ℝ)
    (hBound : ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, ∀ θ : Θ n,
      0 ≤ F n θ ∧ F n θ ≤ A / (m : ℝ) + D m * ε n) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ θ : Θ n, 0 ≤ F n θ ∧ F n θ < η := by
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A / η + 1)
  have hBase : 0 ≤ 2 * A / η := div_nonneg (by linarith) hη.le
  have hmr : (0 : ℝ) < m := by linarith
  have hmNat : 0 < m := by exact_mod_cast hmr
  have hFirst : A / (m : ℝ) < η / 2 := by
    apply (div_lt_iff₀ hmr).mpr
    have hh := (div_lt_iff₀ hη).mp (show 2 * A / η < (m : ℝ) by linarith)
    nlinarith
  have hDlim : Tendsto (fun n => D m * ε n) atTop (nhds 0) := by
    simpa only [mul_zero] using! hε.const_mul (D m)
  have hErr := hDlim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < η / 2))
  filter_upwards [hBound m hmNat, hErr] with n hn he
  intro θ
  refine ⟨(hn θ).1, (hn θ).2.trans_lt ?_⟩
  linarith

end EllipticLaw.Section4
