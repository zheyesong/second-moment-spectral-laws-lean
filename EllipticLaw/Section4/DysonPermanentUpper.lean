module

public import EllipticLaw.Section4.ActiveGibbsEnergy
public import EllipticLaw.Section4.DysonVariationalUpper
public import EllipticLaw.Section4.RevealedEntropyLimit

/-! # The entropy-to-Dyson upper comparison for diffuse profiles

The finite solution is input. No Brown-potential identification is asserted.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem activity_log_permanent_revealed_functional_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hdiag : ∀ i, S i i = 0)
    (m : ℕ) (hm : 0 < m) :
    let P := activityGibbsLaw S q hS hq
    Real.log (Matrix.permanent (activityMatrix S q)) ≤
      randomRevealAverage P permutationActivityBit m hm
        (fun Q => edgeVariationalFunctional S q (activeEdgeMarginal Q)) +
        (m : ℝ) * Real.log 2 + max 0 (revealedActiveEntropyGap P m hm) := by
  intro P
  have heq : (fun Q : FiniteLaw (Equiv.Perm ι) => edgeVariationalFunctional S q (activeEdgeMarginal Q)) =
      fun Q => activeActivityEnergy S q Q + activeEdgeEntropy (activeEdgeMarginal Q) := by
    funext Q
    exact (activeActivityEnergy_add_entropy S q Q).symm
  rw [heq, randomRevealAverage_add, randomRevealAverage_active_energy S q hdiag]
  have hh := entropy_le_revealed_active_entropy P m hm
  have he := activity_gibbs_log_permanent_active_energy S q hS hq hdiag
  change Real.log (Matrix.permanent (activityMatrix S q)) = activeActivityEnergy S q P + P.entropy at he
  linarith

theorem activity_log_permanent_dyson_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hdiag : ∀ i, S i i = 0)
    {η : ℝ} (hη : 0 < η) (D : PositiveDysonSolution S q η) (m : ℕ) (hm : 0 < m) :
    let P := activityGibbsLaw S q hS hq
    Real.log (Matrix.permanent (activityMatrix S q)) ≤ D.finitePotential +
      (m : ℝ) * Real.log 2 + max 0 (revealedActiveEntropyGap P m hm) := by
  intro P
  have hh := activity_log_permanent_revealed_functional_bound S q hS hq hdiag m hm
  have hu : randomRevealAverage P permutationActivityBit m hm
      (fun Q => edgeVariationalFunctional S q (activeEdgeMarginal Q)) ≤ D.finitePotential := by
    change (∑ r, (randomRevealLaw P permutationActivityBit m hm).mass r *
      edgeVariationalFunctional S q (activeEdgeMarginal (randomRevealPosterior P permutationActivityBit m r))) ≤ _
    calc
      _ ≤ ∑ r, (randomRevealLaw P permutationActivityBit m hm).mass r * D.finitePotential := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul_of_nonneg_left _ ((randomRevealLaw P permutationActivityBit m hm).nonneg r)
        exact D.variational_upper hS hq hη (reveal_active_edge_admissible S q hS hq permutationActivityBit m r)
      _ = _ := by rw [← Finset.sum_mul, (randomRevealLaw P permutationActivityBit m hm).total, one_mul]
  dsimp only at hh
  linarith

theorem uniform_log_permanent_dyson_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (hdiag : ∀ n i, S.S n i i = 0) {q₀ c ε : ℝ}
    (hq₀ : 0 < q₀) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i)
      (η : ℝ) (hη : 0 < η) (D : PositiveDysonSolution (S.S n) q η),
      Real.log (Matrix.permanent (activityMatrix (S.S n) q)) ≤
        D.finitePotential + (n + 1 : ℝ) * (c * Real.log 2 + ε) + Real.log 2 := by
  filter_upwards [uniform_revealed_entropy_excess S hS hlog hq₀ hc hε] with n hn
  intro q hq η hη D
  let P := activityGibbsLaw (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))
  have hh := activity_log_permanent_dyson_bound (S.S n) q (S.nonneg n)
    (fun i => hq₀.trans_le (hq i)) (hdiag n) hη D (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
  have he := (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mp (hn q hq)
  have hm := fractionRevealDepth_information_bound hc.le n
  dsimp only at hh
  nlinarith

end EllipticLaw.Section4
