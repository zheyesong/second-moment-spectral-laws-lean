module

public import EllipticLaw.Section4.LogarithmicRowTails

/-! # Vanishing diffuse-edge error envelopes -/

@[expose] public section
noncomputable section
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diffuse_error_tendsto_zero {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (nhds 0)) {q₀ : ℝ} (hq₀ : 0 < q₀) (C : ℝ) :
    Tendsto (fun n => Real.sqrt (ε n / q₀) + 2 * C / Real.log (q₀ / ε n)) atTop (nhds 0) := by
  have hs : Tendsto (fun n => Real.sqrt (ε n / q₀)) atTop (nhds 0) := by
    simpa only [zero_div, Real.sqrt_zero, Function.comp_def] using!
      Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.div_const q₀)
  have hright : Tendsto ε atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hε⟩
  have hratio : Tendsto (fun n => q₀ / ε n) atTop atTop := by
    simpa only [Pi.inv_apply, div_eq_mul_inv] using! hright.inv_tendsto_nhdsGT_zero.const_mul_atTop hq₀
  have hlog : Tendsto (fun n => Real.log (q₀ / ε n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hratio
  have hh := hs.add (hlog.inv_tendsto_atTop.const_mul (2 * C))
  simpa only [mul_zero, add_zero, div_eq_mul_inv, Pi.inv_apply] using! hh

theorem GeneralProfileSequence.exists_positive_vanishing_entry_bound (S : GeneralProfileSequence)
    (h : VanishingMaxEntry S) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ (∀ n i j, S.S n i j ≤ ε n) ∧
      Tendsto ε atTop (nhds 0) := by
  obtain ⟨ε, he, hlim⟩ := h
  have hn (n : ℕ) : 0 ≤ ε n := (S.nonneg n 0 0).trans (he n 0 0)
  refine ⟨fun n => ε n + 1 / (n + 1 : ℝ), ?_, ?_, ?_⟩
  · intro n
    exact add_pos_of_nonneg_of_pos (hn n) (by positivity)
  · intro n i j
    exact (he n i j).trans (le_add_of_nonneg_right (by positivity))
  · simpa only [add_zero] using hlim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end EllipticLaw.Section4
