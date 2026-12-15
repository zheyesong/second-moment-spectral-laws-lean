module

public import EllipticLaw.Section4.DysonPermanentUpper
public import EllipticLaw.Section4.ProfileMonotonicity

/-! # Uniform entropy comparison with any positive-height Dyson solution

The comparison here is with the displayed finite functional. Its Brown-potential
interpretation is not part of these theorems.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem activity_log_permanent_variational_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hdiag : ∀ i, S i i = 0)
    {B : ℝ} (hB : ∀ x, AdmissibleEdgeProfile S x → edgeVariationalFunctional S q x ≤ B)
    (m : ℕ) (hm : 0 < m) :
    let P := activityGibbsLaw S q hS hq
    Real.log (Matrix.permanent (activityMatrix S q)) ≤ B +
      (m : ℝ) * Real.log 2 + max 0 (revealedActiveEntropyGap P m hm) := by
  intro P
  have hh := activity_log_permanent_revealed_functional_bound S q hS hq hdiag m hm
  have hu : randomRevealAverage P permutationActivityBit m hm
      (fun Q => edgeVariationalFunctional S q (activeEdgeMarginal Q)) ≤ B := by
    change (∑ r, (randomRevealLaw P permutationActivityBit m hm).mass r *
      edgeVariationalFunctional S q (activeEdgeMarginal (randomRevealPosterior P permutationActivityBit m r))) ≤ _
    calc
      _ ≤ ∑ r, (randomRevealLaw P permutationActivityBit m hm).mass r * B := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul_of_nonneg_left _ ((randomRevealLaw P permutationActivityBit m hm).nonneg r)
        exact hB _ (reveal_active_edge_admissible S q hS hq permutationActivityBit m r)
      _ = _ := by rw [← Finset.sum_mul, (randomRevealLaw P permutationActivityBit m hm).total, one_mul]
  dsimp only at hh
  linarith

theorem reduced_activity_log_permanent_dyson_bound (T S : Profile ι) (q : ι → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hS : ∀ i j, 0 ≤ S i j) (hTS : ∀ i j, T i j ≤ S i j)
    (hq : ∀ i, 0 < q i) (hdiag : ∀ i, T i i = 0)
    {η : ℝ} (hη : 0 < η) (D : PositiveDysonSolution S q η) (m : ℕ) (hm : 0 < m) :
    let P := activityGibbsLaw T q hT hq
    Real.log (Matrix.permanent (activityMatrix T q)) ≤ D.finitePotential +
      (m : ℝ) * Real.log 2 + max 0 (revealedActiveEntropyGap P m hm) := by
  apply activity_log_permanent_variational_bound T q hT hq hdiag _ m hm
  intro x hx
  exact (edgeVariationalFunctional_mono_profile hx hT hTS q).trans
    (D.variational_upper hS hq hη (hx.mono hT hTS))

theorem uniform_general_log_permanent_dyson_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ c ε : ℝ} (hq₀ : 0 < q₀) (hc : 0 < c) (hε : 0 < ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i)
        (η : ℝ) (hη : 0 < η) (D : PositiveDysonSolution (S.S n) q η),
        Real.log (Matrix.permanent (activityMatrix (S.S n) q)) ≤
          D.finitePotential + (n + 1 : ℝ) * (c * Real.log 2 + ε + e n) + Real.log 2 := by
  obtain ⟨a, ha, hlim⟩ := hS
  refine ⟨fun n => a n / q₀, by simpa only [zero_div] using hlim.div_const q₀, ?_⟩
  filter_upwards [uniform_revealed_entropy_excess S.eraseDiagonal (erasedDiagonal_vanishing S ⟨a, ha, hlim⟩)
    (erasedDiagonal_boundedLogRows S hlog) hq₀ hc hε] with n hn
  intro q hq η hη D
  have hq' (i : Fin (n + 1)) : 0 < q i := hq₀.trans_le (hq i)
  have hh := reduced_activity_log_permanent_dyson_bound (removeDiagonal (S.S n)) (S.S n) q
    (removeDiagonal_nonneg _ (S.nonneg n)) (S.nonneg n) (removeDiagonal_le _ (S.nonneg n)) hq'
    (fun i => by simp only [removeDiagonal, if_true]) hη D
    (fractionRevealDepth c n) (fractionRevealDepth_pos hc n)
  have he := (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mp (hn q hq)
  have hm := fractionRevealDepth_information_bound hc.le n
  have hd := log_activity_permanent_removeDiagonal_uniform_bound (S.S n) q (S.nonneg n)
    hq₀ hq (fun i => ha n i i)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hd
  dsimp only [GeneralProfileSequence.eraseDiagonal] at he
  dsimp only at hh
  nlinarith

theorem uniform_log_permanent_dyson_excess (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i)
      (η : ℝ) (hη : 0 < η) (D : PositiveDysonSolution (S.S n) q η),
      (Real.log (Matrix.permanent (activityMatrix (S.S n) q)) - D.finitePotential) / (n + 1 : ℝ) ≤ ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let c := ε / (8 * Real.log 2)
  have hc : 0 < c := div_pos hε (mul_pos (by norm_num) hL)
  have hcL : c * Real.log 2 = ε / 8 := by dsimp only [c]; field_simp
  obtain ⟨e, he, hbound⟩ := uniform_general_log_permanent_dyson_upper S hS hlog hq₀ hc
    (show 0 < ε / 8 by linarith)
  have he' : ∀ᶠ n in atTop, e n < ε / 4 := he.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  have hconst : Tendsto (fun n : ℕ => Real.log 2 / (n + 1 : ℝ)) atTop (nhds 0) := by
    exact_mod_cast (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  have hl : ∀ᶠ n : ℕ in atTop, Real.log 2 / (n + 1 : ℝ) < ε / 4 :=
    hconst.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  filter_upwards [hbound, he', hl] with n hn hen hln
  intro q hq η hη D
  have hh := hn q hq η hη D
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hl' := (div_lt_iff₀ hN).mp hln
  rw [hcL] at hh
  apply (div_le_iff₀ hN).mpr
  nlinarith

end EllipticLaw.Section4
