module

public import EllipticLaw.Section4.PlanarDysonComparison

/-! # Uniform local L1 positive-excess convergence for all diagonal fields

This proves the upper-comparison side relative to the constructed finite Dyson
limit. The opposite inequality and Brown-potential identification are separate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniform_localPositiveDysonError_small (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (a : Fin (n + 1) → ℂ), localPositiveDysonError (S.S n) a (S.nonneg n) R ≤ δ := by
  let A := Real.pi * R ^ 2
  let ε := δ / (A + 1)
  let t := min 1 (δ / (2 * Real.pi))
  have hA : 0 ≤ A := mul_nonneg Real.pi_pos.le (sq_nonneg R)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hδ (mul_pos (by norm_num) Real.pi_pos))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hεeq : ε * (A + 1) = δ := div_mul_cancel₀ _ (by linarith : A + 1 ≠ 0)
  have hteq : t * (2 * Real.pi) ≤ δ :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)).mp (min_le_right _ _)
  have hsmall : A * (ε / 2) + Real.pi * t / 2 ≤ δ := by nlinarith
  filter_upwards [uniform_localPositiveDysonError_floor_bound S hS hlog hR ht ht1 hε] with n hn
  intro a
  exact (hn a).trans hsmall

theorem localPositiveDysonError_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {R : ℝ} (hR : 0 ≤ R) (a : (n : ℕ) → Fin (n + 1) → ℂ) :
    Tendsto (fun n => localPositiveDysonError (S.S n) (a n) (S.nonneg n) R) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Filter.Eventually.of_forall (fun n => hb.trans_le (localPositiveDysonError_nonneg (S.S n) (a n) (S.nonneg n) R))
  · intro b hb
    filter_upwards [uniform_localPositiveDysonError_small S hS hlog hR (show 0 < b / 2 by linarith)] with n hn
    exact (hn (a n)).trans_lt (by linarith)

def uniformLocalPositiveDysonError (S : GeneralProfileSequence) (R : ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (fun a : Fin (n + 1) → ℂ => localPositiveDysonError (S.S n) a (S.nonneg n) R))

theorem uniformLocalPositiveDysonError_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (uniformLocalPositiveDysonError S R) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [uniform_localPositiveDysonError_small S hS hlog hR zero_lt_one] with n hn
    have hbound : BddAbove (Set.range (fun a : Fin (n + 1) → ℂ => localPositiveDysonError (S.S n) a (S.nonneg n) R)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact hn a
    have hh := le_csSup hbound (Set.mem_range_self (f := fun a : Fin (n + 1) → ℂ =>
      localPositiveDysonError (S.S n) a (S.nonneg n) R) (fun _ => 0))
    exact hb.trans_le ((localPositiveDysonError_nonneg (S.S n) (fun _ => 0) (S.nonneg n) R).trans hh)
  · intro b hb
    filter_upwards [uniform_localPositiveDysonError_small S hS hlog hR (show 0 < b / 2 by linarith)] with n hn
    have hne : (Set.range (fun a : Fin (n + 1) → ℂ => localPositiveDysonError (S.S n) a (S.nonneg n) R)).Nonempty :=
      ⟨_, ⟨fun _ => 0, rfl⟩⟩
    have hh : uniformLocalPositiveDysonError S R n ≤ b / 2 := by
      apply csSup_le hne
      rintro _ ⟨a, rfl⟩
      exact hn a
    exact hh.trans_lt (by linarith)

end EllipticLaw.Section4
