module

public import EllipticLaw.Section5.RadialVariationalKernel
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Convexity and monotonicity of t ↦ G(exp t,q), including the join -/

@[expose] public section
noncomputable section
open Filter Topology
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def logarithmicRadialKernel (q t : ℝ) : ℝ :=
  if t ≤ Real.log q then Real.log q else t - 1 + q * Real.exp (-t)

theorem logarithmicRadialKernel_eq {q : ℝ} (hq : 0 < q) (t : ℝ) :
    logarithmicRadialKernel q t = radialVariationalKernel (Real.exp t) q := by
  have hi : Real.exp t ≤ q ↔ t ≤ Real.log q := by
    rw [← Real.exp_log hq, Real.exp_le_exp, Real.log_exp]
  unfold logarithmicRadialKernel radialVariationalKernel
  simp only [hi, Real.log_exp, Real.exp_neg, div_eq_mul_inv]

theorem logarithmicRadialKernel_raw_hasDerivAt (q t : ℝ) :
    HasDerivAt (fun x : ℝ => x - 1 + q * Real.exp (-x))
      (1 - q * Real.exp (-t)) t := by
  have h := ((hasDerivAt_id t).sub_const 1).add (((hasDerivAt_id t).neg.exp).const_mul q)
  simp only [Pi.neg_apply, id_eq] at h
  convert h using 1 <;> (first | rfl | ring)

theorem logarithmicRadialKernel_hasDerivAt {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (logarithmicRadialKernel q) (max (1 - q * Real.exp (-t)) 0) t := by
  rcases lt_trichotomy t (Real.log q) with ht | he | ht
  · have hb : 1 - q * Real.exp (-t) ≤ 0 := by
      have hh : Real.exp t ≤ q := by simpa only [Real.exp_log hq] using Real.exp_le_exp.mpr ht.le
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have hd := (one_le_div (Real.exp_pos t)).mpr hh
      linarith
    rw [max_eq_right hb]
    apply (hasDerivAt_const t (Real.log q)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with x hx
    exact if_pos hx.le
  · subst t
    have hExp : q * Real.exp (-Real.log q) = 1 := by
      rw [Real.exp_neg, Real.exp_log hq, mul_inv_cancel₀ hq.ne']
    have hValue : Real.log q - 1 + q * Real.exp (-Real.log q) = Real.log q := by rw [hExp]; ring
    have hl : HasDerivWithinAt (logarithmicRadialKernel q) 0 (Set.Iic (Real.log q)) (Real.log q) := by
      apply (hasDerivAt_const (Real.log q) (Real.log q)).hasDerivWithinAt.congr
      · intro x hx
        exact if_pos hx
      · exact if_pos le_rfl
    have hr : HasDerivWithinAt (logarithmicRadialKernel q) 0 (Set.Ici (Real.log q)) (Real.log q) := by
      have hd := logarithmicRadialKernel_raw_hasDerivAt q (Real.log q)
      rw [hExp, sub_self] at hd
      apply hd.hasDerivWithinAt.congr
      · intro x hx
        by_cases hx' : x ≤ Real.log q
        · have hxe : x = Real.log q := le_antisymm hx' hx
          subst x
          exact (if_pos le_rfl).trans hValue.symm
        · exact if_neg hx'
      · exact (if_pos le_rfl).trans hValue.symm
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ, hExp, sub_self, max_self] using hl.union hr
  · have hb : 0 ≤ 1 - q * Real.exp (-t) := by
      have hh : q ≤ Real.exp t := by simpa only [Real.exp_log hq] using Real.exp_le_exp.mpr ht.le
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have hd := (div_le_one (Real.exp_pos t)).mpr hh
      linarith
    rw [max_eq_left hb]
    apply (logarithmicRadialKernel_raw_hasDerivAt q t).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact if_neg (not_le.mpr hx)

theorem logarithmicRadialKernel_monotone {q : ℝ} (hq : 0 < q) :
    Monotone (logarithmicRadialKernel q) :=
  monotone_of_hasDerivAt_nonneg (logarithmicRadialKernel_hasDerivAt hq)
    (fun t => le_max_right _ _)

theorem logarithmicRadialKernel_convex {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ Set.univ (logarithmicRadialKernel q) := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · intro t _
    exact (logarithmicRadialKernel_hasDerivAt hq t).continuousAt.continuousWithinAt
  · intro t _
    exact (logarithmicRadialKernel_hasDerivAt hq t).differentiableAt.differentiableWithinAt
  · intro s _ t _ hst
    rw [(logarithmicRadialKernel_hasDerivAt hq s).deriv,
      (logarithmicRadialKernel_hasDerivAt hq t).deriv]
    apply max_le_max _ le_rfl
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hst)) hq.le
    linarith

end EllipticLaw.Section5
