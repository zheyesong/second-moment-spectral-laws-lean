module

public import EllipticLaw.Section5.CFCTraceApproximation

/-! # Compact spectral moment convergence gives continuous trace convergence

The proof uses the Cauchy criterion, so no auxiliary limit operator is assumed.
-/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

universe u
variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
  [∀ n, PartialOrder (A n)] [∀ n, StarOrderedRing (A n)]

theorem cfc_polynomial_trace_converges (τ : (n : ℕ) → A n →L[ℂ] ℂ)
    (X : (n : ℕ) → A n) (hX : ∀ n, IsSelfAdjoint (X n))
    (hmom : ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun n => (τ n (X n ^ k)).re) atTop (nhds c))
    (p : Polynomial ℝ) :
    ∃ c : ℝ, Tendsto (fun n => (τ n (cfc p.eval (X n))).re) atTop (nhds c) := by
  classical
  choose c hc using hmom
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * c k, ?_⟩
  simp_rw [cfc_trace_polynomial_sum _ _ (hX _)]
  exact tendsto_finsetSum _ (fun k _ => (hc k).const_mul (p.coeff k))

theorem continuous_cfc_trace_converges (τ : (n : ℕ) → A n →L[ℂ] ℂ)
    (hτ : ∀ n, ‖τ n‖ ≤ 1) (X : (n : ℕ) → A n) (hX : ∀ n, IsSelfAdjoint (X n))
    {a b : ℝ} (hs : ∀ n, spectrum ℝ (X n) ⊆ Set.Icc a b)
    (hmom : ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun n => (τ n (X n ^ k)).re) atTop (nhds c))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c : ℝ, Tendsto (fun n => (τ n (cfc f (X n))).re) atTop (nhds c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / 3) he3
  have hApprox (n : ℕ) :
      |(τ n (cfc f (X n))).re - (τ n (cfc p.eval (X n))).re| ≤ ε / 3 := by
    apply cfc_trace_difference_bound (τ n) (hτ n) _ (hX n) _ _
      (hf.mono (hs n)) p.continuous.continuousOn he3.le
    intro x hx
    simpa only [abs_sub_comm] using (hp x (hs n hx)).le
  obtain ⟨c, hc⟩ := cfc_polynomial_trace_converges τ X hX hmom p
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) he3
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmn := hN m hm n hn
  rw [Real.dist_eq] at hmn ⊢
  have h1 := abs_sub_le (τ m (cfc f (X m))).re
    (τ m (cfc p.eval (X m))).re (τ n (cfc f (X n))).re
  have h2 := abs_sub_le (τ m (cfc p.eval (X m))).re
    (τ n (cfc p.eval (X n))).re (τ n (cfc f (X n))).re
  have hnBound := hApprox n
  rw [abs_sub_comm] at hnBound
  linarith [hApprox m]

end EllipticLaw.Section5
