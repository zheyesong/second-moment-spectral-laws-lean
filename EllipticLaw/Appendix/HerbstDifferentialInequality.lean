module

public import EllipticLaw.Basic

/-! # The scalar differential inequality in the Herbst log-MGF argument -/

@[expose] public section

noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem herbst_differential_bound (ψ ψ' : ℝ → ℝ) (hD : ∀ t, HasDerivAt ψ (ψ' t) t)
    (h0 : ψ 0 = 0) (A : ℝ)
    (hineq : ∀ t : ℝ, 0 < t → t * ψ' t - ψ t ≤ A * t ^ 2)
    {t : ℝ} (ht : 0 ≤ t) : ψ t ≤ ψ' 0 * t + A * t ^ 2 := by
  rcases ht.eq_or_lt with ht | ht
  · rw [← ht, h0]
    simp
  · let Q : ℝ → ℝ := fun s => ψ s / s - A * s
    have hQD : ∀ s : ℝ, 0 < s →
        HasDerivAt Q ((ψ' s * s - ψ s) / s ^ 2 - A) s := by
      intro s hs
      convert ((hD s).div (hasDerivAt_id s) hs.ne').sub ((hasDerivAt_id s).const_mul A) using 1
      · funext x
        rfl
      · simp only [id_eq, mul_one]
    have hanti : AntitoneOn Q (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun s hs => (hQD s hs).continuousAt.continuousWithinAt)
      · intro s hs
        exact (hQD s (by simpa only [interior_Ioi, Set.mem_Ioi] using! hs)).differentiableAt.differentiableWithinAt
      · simp only [interior_Ioi]
        intro s hs
        rw [(hQD s hs).deriv]
        have hh : (ψ' s * s - ψ s) / s ^ 2 ≤ A :=
          (div_le_iff₀ (sq_pos_of_pos hs)).mpr (by simpa only [mul_comm] using hineq s hs)
        linarith
    have hratio : Tendsto (fun s => ψ s / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ' 0)) := by
      simpa only [zero_add, h0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (hD 0).tendsto_slope_zero_right
    have hlinear : Tendsto (fun s : ℝ => A * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero, id_eq] using
        ((show Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) from
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul A)
    have hlim : Tendsto Q (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ' 0)) := by
      simpa only [sub_zero] using hratio.sub hlinear
    have hevent : ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), Q t ≤ Q s := by
      have hlt : ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
      exact hanti hs ht hst.le
    have hbound : Q t ≤ ψ' 0 := ge_of_tendsto hlim hevent
    have hh : ψ t / t ≤ ψ' 0 + A * t := by dsimp [Q] at hbound; linarith
    have hm := (div_le_iff₀ ht).mp hh
    nlinarith

theorem herbst_differential_bound_all (ψ ψ' : ℝ → ℝ)
    (hD : ∀ t, HasDerivAt ψ (ψ' t) t) (h0 : ψ 0 = 0) (A : ℝ)
    (hineq : ∀ t : ℝ, t * ψ' t - ψ t ≤ A * t ^ 2) (t : ℝ) :
    ψ t ≤ ψ' 0 * t + A * t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact herbst_differential_bound ψ ψ' hD h0 A (fun s _ => hineq s) ht
  · have hDneg : ∀ s, HasDerivAt (fun s => ψ (-s)) (-ψ' (-s)) s := by
      intro s
      simpa only [mul_neg, mul_one, Function.comp_def, id_eq] using!
        (hD (-s)).comp s (hasDerivAt_id s).neg
    have hh := herbst_differential_bound (fun s => ψ (-s)) (fun s => -ψ' (-s))
      hDneg (by simpa using h0) A (fun s _ => by
        have hi := hineq (-s)
        nlinarith) (neg_nonneg.mpr ht)
    simpa only [neg_neg, neg_zero, neg_mul_neg, neg_sq] using hh

end EllipticLaw
