module

public import EllipticLaw.Section4.UniformFixedMomentLimit

/-! # Uniform smallness and a common square-root comparison modulus -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniform_sSup_tendsto_zero {Θ : ℕ → Type*} [∀ n, Nonempty (Θ n)]
    (F : (n : ℕ) → Θ n → ℝ)
    (hF : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ θ, 0 ≤ F n θ ∧ F n θ < η) :
    Tendsto (fun n => sSup (Set.range (F n))) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [hF 1 zero_lt_one] with n hn
    have hBound : BddAbove (Set.range (F n)) := ⟨1, fun y hy => by obtain ⟨θ, rfl⟩ := hy; exact (hn θ).2.le⟩
    let θ : Θ n := Classical.choice inferInstance
    exact hb.trans_le ((hn θ).1.trans (le_csSup hBound (Set.mem_range_self θ)))
  · intro b hb
    filter_upwards [hF (b / 2) (by linarith)] with n hn
    have hh : sSup (Set.range (F n)) ≤ b / 2 := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨θ, rfl⟩
      exact (hn θ).2.le
    exact hh.trans_lt (by linarith)

theorem uniform_small_of_sqrt_comparison {Θ : ℕ → Type*} [∀ n, Nonempty (Θ n)]
    (F G : (n : ℕ) → Θ n → ℝ)
    (hF : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ θ, 0 ≤ F n θ ∧ F n θ < η)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (nhds 0)) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hBound : ∀ᶠ n in atTop, ∀ θ, 0 ≤ G n θ ∧
      G n θ ≤ K * (Real.sqrt (A * F n θ) + F n θ + A * t n)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ θ, 0 ≤ G n θ ∧ G n θ < η := by
  let Q := fun n => sSup (Set.range (F n))
  have hQ := uniform_sSup_tendsto_zero F hF
  have hMod : Tendsto (fun n => K * (Real.sqrt (A * Q n) + Q n + A * t n)) atTop (nhds 0) := by
    have hh := (((hQ.const_mul A).sqrt.add hQ).add (ht.const_mul A)).const_mul K
    simpa only [mul_zero, Real.sqrt_zero, add_zero] using! hh
  intro η hη
  filter_upwards [hF 1 zero_lt_one, hBound, hMod.eventually (eventually_lt_nhds hη)] with n hn hbn hm
  intro θ
  have hSup : F n θ ≤ Q n := le_csSup
    (show BddAbove (Set.range (F n)) from ⟨1, fun y hy => by obtain ⟨x, rfl⟩ := hy; exact (hn x).2.le⟩)
    (Set.mem_range_self θ)
  refine ⟨(hbn θ).1, (hbn θ).2.trans_lt (lt_of_le_of_lt ?_ hm)⟩
  apply mul_le_mul_of_nonneg_left _ hK
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSup hA)) hSup) (le_refl _)

end EllipticLaw.Section4
