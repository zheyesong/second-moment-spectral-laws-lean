module

public import EllipticLaw.Section4.LogarithmicRowTails

/-! # A diffuse envelope in the unit interval for bounded-row profiles -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem bounded_diffuse_profile_envelope (S : GeneralProfileSequence) (hS : VanishingMaxEntry S)
    {M : ℝ} (hM : 0 < M) (hrow : ∀ n i, ∑ j, S.S n i j ≤ M) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) ∧
      (∀ n i j, S.S n i j ≤ M * ε n) ∧ Tendsto ε atTop (nhds 0) := by
  obtain ⟨δ, hδ, hδlim⟩ := hS
  let ε := fun n => min 1 (max 0 (δ n / M))
  refine ⟨ε, (fun n => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩), ?_, ?_⟩
  · intro n i j
    have hEntry : S.S n i j ≤ M :=
      (Finset.single_le_sum (fun k _ => S.nonneg n i k) (Finset.mem_univ j)).trans (hrow n i)
    have hDiv : S.S n i j / M ≤ ε n := le_min
      ((div_le_one hM).mpr hEntry)
      ((div_le_div_of_nonneg_right (hδ n i j) hM.le).trans (le_max_right _ _))
    have hh := (div_le_iff₀ hM).mp hDiv
    simpa only [mul_comm] using hh
  · have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have hZero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
    have hh := hOne.min (hZero.max (hδlim.div_const M))
    simpa only [zero_div, max_self, min_eq_right zero_le_one] using! hh

end EllipticLaw.Section4
