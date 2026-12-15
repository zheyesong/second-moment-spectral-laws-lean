module

public import EllipticLaw.Section4.AveragedActiveEntropy
public import EllipticLaw.Section4.UniformRevealedDiffuseness

/-! # Normalized norm errors and the regularization limit -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem sqrt_product_linear_bound {A B N e C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hN : 0 ≤ N) (he : 0 ≤ e) (hC : 0 ≤ C) (hAe : A ≤ N * e) (hBC : B ≤ N * C) :
    Real.sqrt A * Real.sqrt B ≤ N * (Real.sqrt e * Real.sqrt C) := by
  have hh := mul_le_mul (Real.sqrt_le_sqrt hAe) (Real.sqrt_le_sqrt hBC)
    (Real.sqrt_nonneg B) (Real.sqrt_nonneg (N * e))
  rw [Real.sqrt_mul hN, Real.sqrt_mul hN] at hh
  have ht : (Real.sqrt N * Real.sqrt e) * (Real.sqrt N * Real.sqrt C) =
      N * (Real.sqrt e * Real.sqrt C) := by
    calc
      _ = Real.sqrt N ^ 2 * (Real.sqrt e * Real.sqrt C) := by ring
      _ = _ := by rw [Real.sq_sqrt hN]
  exact hh.trans_eq ht

theorem sqrt_linear_bound {A N e : ℝ} (hN : 0 ≤ N) (hAe : A ≤ N * e) :
    Real.sqrt N * Real.sqrt A ≤ N * Real.sqrt e := by
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAe) (Real.sqrt_nonneg N)
  rw [Real.sqrt_mul hN] at hh
  have ht : Real.sqrt N * (Real.sqrt N * Real.sqrt e) = N * Real.sqrt e := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hN]
  exact hh.trans_eq ht

def normalizedEntropyNormError (e C δ : ℝ) : ℝ :=
  Real.sqrt e * Real.sqrt C / δ ^ 2 + Real.sqrt e / δ

theorem normalizedEntropyNormError_nonneg (e C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ normalizedEntropyNormError e C δ := by
  unfold normalizedEntropyNormError
  positivity

theorem normalizedEntropyNormError_tendsto {e : ℕ → ℝ} (he : Tendsto e atTop (nhds 0))
    (C δ : ℝ) : Tendsto (fun n => normalizedEntropyNormError (e n) C δ) atTop (nhds 0) := by
  have hh := ((he.sqrt.mul (tendsto_const_nhds (x := Real.sqrt C))).div_const (δ ^ 2)).add
    (he.sqrt.div_const δ)
  simpa only [normalizedEntropyNormError, Real.sqrt_zero, zero_mul, zero_div, add_zero] using hh

theorem normalized_mean_entropy_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ρ : FiniteLaw κ) (K : κ → FiniteLaw (Equiv.Perm ι)) {δ e C : ℝ}
    (hδ : 0 < δ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hx : (∑ r, ρ.mass r * profileFrobeniusSq (activeEdgeMarginal (K r))) ≤ (Fintype.card ι : ℝ) * e)
    (hK : (∑ r, ρ.mass r * profileFrobeniusSq (activityCovariance (K r))) ≤ (Fintype.card ι : ℝ) * C) :
    (∑ r, ρ.mass r * (K r).entropy) -
      (∑ r, ρ.mass r * activeEdgeEntropy (activeEdgeMarginal (K r))) ≤
        (Fintype.card ι : ℝ) * (2 * δ + normalizedEntropyNormError e C δ) := by
  have hh := mean_active_entropy_bound ρ K hδ
  have hc := sqrt_product_linear_bound
    (Finset.sum_nonneg (fun r _ => mul_nonneg (ρ.nonneg r) (profileFrobeniusSq_nonneg _)))
    (Finset.sum_nonneg (fun r _ => mul_nonneg (ρ.nonneg r) (profileFrobeniusSq_nonneg _)))
    (Nat.cast_nonneg (Fintype.card ι)) he hC hx hK
  have hs := sqrt_linear_bound (Nat.cast_nonneg (Fintype.card ι)) hx
  have hc' := div_le_div_of_nonneg_right hc (sq_nonneg δ)
  have hs' := div_le_div_of_nonneg_right hs hδ.le
  calc
    _ ≤ 2 * (Fintype.card ι : ℝ) * δ +
        ((Fintype.card ι : ℝ) * (Real.sqrt e * Real.sqrt C)) / δ ^ 2 +
        ((Fintype.card ι : ℝ) * Real.sqrt e) / δ := by linarith
    _ = _ := by unfold normalizedEntropyNormError; ring

/-- A nonnegative error bounded by every fixed regularization tends to zero. -/
theorem tendsto_zero_of_regularized_bounds {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hreg : ∀ δ : ℝ, 0 < δ → ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
      ∀ᶠ n in atTop, f n ≤ 2 * δ + e n) : Tendsto f atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (hf n))
  · intro b hb
    obtain ⟨e, he, hevent⟩ := hreg (b / 4) (by linarith)
    have ht : ∀ᶠ n in atTop, e n < b / 2 := he.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < b / 2))
    filter_upwards [hevent, ht] with n hn hn'
    linarith

end EllipticLaw.Section4
