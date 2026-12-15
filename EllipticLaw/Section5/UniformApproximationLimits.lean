module

public import EllipticLaw.Section5.CompactCFCMomentConvergence

/-! # Arbitrarily close convergent approximations make a real sequence converge -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5

theorem converges_of_uniform_convergent_approximations (u : ℕ → ℝ)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℝ,
      (∃ c : ℝ, Tendsto v atTop (nhds c)) ∧ ∀ n, |u n - v n| ≤ ε) :
    ∃ c : ℝ, Tendsto u atTop (nhds c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨v, ⟨c, hc⟩, hv⟩ := hApprox (ε / 3) he3
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) he3
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmn := hN m hm n hn
  rw [Real.dist_eq] at hmn ⊢
  have h1 := abs_sub_le (u m) (v m) (u n)
  have h2 := abs_sub_le (v m) (v n) (u n)
  have hnBound := hv n
  rw [abs_sub_comm] at hnBound
  linarith [hv m]

theorem tendsto_zero_of_uniform_zero_approximations (u : ℕ → ℝ)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℝ,
      Tendsto v atTop (nhds 0) ∧ ∀ n, |u n - v n| ≤ ε) :
    Tendsto u atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he2 : 0 < ε / 2 := by positivity
  obtain ⟨v, hv, hBound⟩ := hApprox (ε / 2) he2
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 2) he2] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have h := abs_sub_le (u n) (v n) 0
  rw [sub_zero, sub_zero] at h
  linarith [hBound n]

end EllipticLaw.Section5
