module

public import EllipticLaw.Appendix.InducedRowBounds
public import EllipticLaw.Appendix.GoodSubsetAsymptotics

/-! # Appendix A.2: uniform mean row convergence along good subsets -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- Every sequence of good subsets has the claimed off-diagonal mean row sum. -/
theorem goodSubset_offDiagonal_mean_tendsto (S : ProfileSequence) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (J : (n : ℕ) → Finset (Fin (n + 1)))
    (hJ : ∀ᶠ n in atTop, J n ∈ goodSubsetFamily (S.S n) p
      (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :
    Tendsto (fun n =>
      (∑ i ∈ J n, |(∑ j ∈ (J n).erase i, ρ * S.S n i j) - ρ * (p : ℝ)|) /
        ((J n).card : ℝ)) atTop (nhds 0) := by
  have hδ := S.subsetTolerance_tendsto
  have hsmall : ∀ᶠ n in atTop, subsetTolerance (S.epsilon n) < (p : ℝ) :=
    (tendsto_order.mp hδ).2 _ hp
  have hupper : Tendsto (fun n => ρ *
      (subsetTolerance (S.epsilon n) + subsetTolerance (S.epsilon n) + S.epsilon n) /
        ((p : ℝ) - subsetTolerance (S.epsilon n))) atTop (nhds 0) := by
    have hden := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (p : ℝ)) atTop (nhds (p : ℝ))).sub hδ
    have hraw := (((hδ.add hδ).add S.vanishing).const_mul ρ).div
      hden (by simpa only [sub_zero] using hp.ne')
    simp only [zero_add, mul_zero, sub_zero, zero_div] at hraw
    exact hraw.congr' (Filter.Eventually.of_forall (fun _ => rfl))
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
    div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _))) _ hupper
  filter_upwards [hJ, hsmall] with n hn hs
  exact goodSubset_offDiagonal_mean_deviation (S.S n) (S.stochastic n) p
    (subsetTolerance_nonneg _) (subsetTolerance_nonneg _) (S.epsilon_nonneg n) hρ hs
    (fun i => S.entry_le n i i) (J n) hn

end EllipticLaw
