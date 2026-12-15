module

public import EllipticLaw.Section4.ScalarPermanentPressure
public import Mathlib.Analysis.Convex.Deriv

/-! # The scalar function G in Lemma 5.4

This file proves the matching derivative at the join and concavity in the
squared radius, including the case of zero activity.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def radialVariationalKernel (a q : ℝ) : ℝ :=
  if a ≤ q then Real.log q else Real.log a - 1 + q / a

theorem radialVariationalKernel_zero {q : ℝ} (hq : 0 < q) :
    radialVariationalKernel 0 q = Real.log q := if_pos hq.le

theorem radialVariationalKernel_hasDerivAt {a q : ℝ} (hq : 0 < q) :
    HasDerivAt (radialVariationalKernel a) (1 / max a q) q := by
  rcases lt_trichotomy a q with haq | he | hqa
  · rw [max_eq_right haq.le]
    have hlog : HasDerivAt Real.log (1 / q) q := by
      simpa only [one_div] using Real.hasDerivAt_log hq.ne'
    apply hlog.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds haq] with x hx
    exact if_pos hx.le
  · subst q
    have hlin : HasDerivAt (fun x : ℝ => Real.log a - 1 + x / a) (1 / a) a := by
      simpa only [id_eq] using
        ((hasDerivAt_id a).div_const a).const_add (Real.log a - 1)
    have hl : HasDerivWithinAt (radialVariationalKernel a) (1 / a) (Set.Iic a) a := by
      apply hlin.hasDerivWithinAt.congr
      · intro x hx
        change x ≤ a at hx
        by_cases hax : a ≤ x
        · have he : x = a := le_antisymm hx hax
          subst x
          simp [radialVariationalKernel, hq.ne']
        · exact if_neg hax
      · simp [radialVariationalKernel, hq.ne']
    have hr : HasDerivWithinAt (radialVariationalKernel a) (1 / a) (Set.Ici a) a := by
      have hlog : HasDerivAt Real.log (1 / a) a := by
        simpa only [one_div] using Real.hasDerivAt_log hq.ne'
      apply hlog.hasDerivWithinAt.congr
      · intro x hx
        exact if_pos hx
      · exact if_pos le_rfl
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ, max_self] using hl.union hr
  · rw [max_eq_left hqa.le]
    have hlin : HasDerivAt (fun x : ℝ => Real.log a - 1 + x / a) (1 / a) q := by
      simpa only [id_eq] using
        ((hasDerivAt_id q).div_const a).const_add (Real.log a - 1)
    apply hlin.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hqa] with x hx
    exact if_neg (not_le.mpr hx)

theorem radialVariationalKernel_concave (a : ℝ) :
    ConcaveOn ℝ (Set.Ioi 0) (radialVariationalKernel a) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · intro q hq
    exact (radialVariationalKernel_hasDerivAt hq).continuousAt.continuousWithinAt
  · intro q hq
    exact (radialVariationalKernel_hasDerivAt (interior_subset hq)).differentiableAt.differentiableWithinAt
  · intro p hp q hq hpq
    rw [(radialVariationalKernel_hasDerivAt (interior_subset hp)).deriv,
      (radialVariationalKernel_hasDerivAt (interior_subset hq)).deriv]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le (interior_subset hp) (le_max_right a p))
      (max_le_max_left a hpq)

theorem radialVariationalKernel_ge_log {a q : ℝ} (hq : 0 < q) :
    Real.log q ≤ radialVariationalKernel a q := by
  by_cases haq : a ≤ q
  · exact le_of_eq (if_pos haq).symm
  · have ha : 0 < a := hq.trans (not_le.mp haq)
    have hh := Real.log_le_sub_one_of_pos (div_pos hq ha)
    rw [Real.log_div hq.ne' ha.ne'] at hh
    rw [radialVariationalKernel, if_neg haq]
    linarith

end EllipticLaw.Section5
