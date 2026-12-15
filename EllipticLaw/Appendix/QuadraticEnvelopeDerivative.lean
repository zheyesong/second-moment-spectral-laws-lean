module

public import EllipticLaw.Basic

/-! # Differentiating a quadratic variational envelope

A two-sided trial inequality and continuity of the optimizing coefficient
suffice. No differentiability of the optimizer is assumed.
-/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem quadratic_envelope_slope_error (F K : ℝ → ℝ) (t a : ℝ) (hta : t ≠ a)
    (hupper : F t ≤ F a+(t^2-a^2)*K a)
    (hlower : F a ≤ F t+(a^2-t^2)*K t) :
    |slope F a t-(t+a)*K a| ≤ |t+a| *|K t-K a| := by
  let E := F t-F a-(t^2-a^2)*K a
  have hE : E ≤ 0 := by dsimp [E]; linarith
  have hElow : (t^2-a^2)*(K t-K a) ≤ E := by dsimp [E]; nlinarith [hlower]
  have hAbound : |E| ≤ |(t^2-a^2)*(K t-K a)| := by
    rw [abs_of_nonpos hE]
    have hh := neg_le_abs ((t^2-a^2)*(K t-K a))
    linarith
  have hδ : t-a ≠ 0 := sub_ne_zero.mpr hta
  have hfactor : ((t^2-a^2)*(K t-K a))/(t-a) = (t+a)*(K t-K a) := by
    field_simp
    <;> ring
  calc
    |slope F a t-(t+a)*K a| = |E/(t-a)| := by
      rw [slope_def_field]
      congr 1
      dsimp [E]
      field_simp
      <;> ring
    _ ≤ |((t^2-a^2)*(K t-K a))/(t-a)| := by
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right hAbound (abs_nonneg _)
    _ = |t+a| *|K t-K a| := by rw [hfactor, abs_mul]

theorem hasDerivAt_quadratic_envelope (F K : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hK : ContinuousAt K a)
    (htrial : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s → F t ≤ F s+(t^2-s^2)*K s) :
    HasDerivAt F (2*a*K a) a := by
  let L := nhdsWithin a ({a}ᶜ : Set ℝ)
  have hid : Tendsto (fun t : ℝ => t) L (nhds a) := nhdsWithin_le_nhds
  have hB : Tendsto (fun t => |t+a| *|K t-K a|) L (nhds 0) := by
    have hh := ((hid.add_const a).abs).mul ((hK.tendsto.comp hid).sub_const (K a) |>.abs)
    simpa using hh
  have hG : Tendsto (fun t => (t+a)*K a) L (nhds (2*a*K a)) := by
    convert (hid.add_const a).mul_const (K a) using 1
    ring
  have hbound : ∀ᶠ t in L, |slope F a t-(t+a)*K a| ≤ |t+a| *|K t-K a| := by
    filter_upwards [hid.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with t ht hne
    have hta : t ≠ a := by simpa using hne
    exact quadratic_envelope_slope_error F K t a hta (htrial t ht a ha) (htrial a ha t ht)
  have herr := squeeze_zero' (Filter.Eventually.of_forall (fun t => abs_nonneg
    (slope F a t-(t+a)*K a))) hbound hB
  have hdiff : Tendsto (fun t => slope F a t-(t+a)*K a) L (nhds 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using herr)
  rw [hasDerivAt_iff_tendsto_slope]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hG

end EllipticLaw
