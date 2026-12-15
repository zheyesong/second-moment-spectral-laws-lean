module

public import EllipticLaw.Section5.RadialVariationalFormula

/-! # Monotonicity and continuity in the variance argument of the radial kernel -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem radialVariationalKernel_activity_monotone {q : ℝ} (hq : 0 < q) :
    MonotoneOn (fun a => radialVariationalKernel a q) (Set.Ici 0) := by
  intro a ha b hb hab
  change radialVariationalKernel a q ≤ radialVariationalKernel b q
  by_cases ha0 : a = 0
  · rw [ha0, radialVariationalKernel_zero hq]
    exact radialVariationalKernel_ge_log hq
  · have haP : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbP : 0 < b := haP.trans_le hab
    have h := logarithmicRadialKernel_monotone hq (Real.log_le_log haP hab)
    simpa only [logarithmicRadialKernel_eq hq, Real.exp_log haP, Real.exp_log hbP] using h

theorem radialVariationalKernel_activity_continuousAt {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    ContinuousAt (fun x => radialVariationalKernel x q) a := by
  by_cases ha0 : a = 0
  · subst a
    have hEq : (fun _ : ℝ => Real.log q) =ᶠ[nhds 0] (fun x => radialVariationalKernel x q) := by
      filter_upwards [eventually_lt_nhds hq] with x hx
      exact (if_pos hx.le).symm
    change Tendsto _ (nhds 0) (nhds (radialVariationalKernel 0 q))
    rw [radialVariationalKernel_zero hq]
    exact tendsto_const_nhds.congr' hEq
  · have haP : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hComp := (logarithmicRadialKernel_hasDerivAt hq (Real.log a)).continuousAt.comp
      (Real.continuousAt_log haP.ne')
    have hEq : (fun x => logarithmicRadialKernel q (Real.log x)) =ᶠ[nhds a]
        (fun x => radialVariationalKernel x q) := by
      filter_upwards [eventually_gt_nhds haP] with x hx
      rw [logarithmicRadialKernel_eq hq, Real.exp_log hx]
    change Tendsto _ (nhds a) (nhds (radialVariationalKernel a q))
    have hVal : logarithmicRadialKernel q (Real.log a) = radialVariationalKernel a q := by
      rw [logarithmicRadialKernel_eq hq, Real.exp_log haP]
    rw [← hVal]
    exact hComp.congr' hEq

end EllipticLaw.Section5
