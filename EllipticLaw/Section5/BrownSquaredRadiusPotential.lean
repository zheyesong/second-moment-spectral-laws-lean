module

public import EllipticLaw.Section5.RadialPotentialConcavity
public import EllipticLaw.Section4.FockBrownPointwisePotential
public import EllipticLaw.Section4.FockBrownRadial
public import EllipticLaw.Section4.FiniteRadialDysonPressure
public import EllipticLaw.Section4.FockBrownCompactSupport

/-! # The actual Brown radial pressure and its concavity in squared radius -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrown_radialPressure_eq_finiteDyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (t : ℝ) :
    radialLogPressure (fockBrownMeasure S hS (fun _ => 0)) t = finiteRadialDysonPressure S hS t := by
  let z : ℂ := Real.exp (t / 2)
  have hQ : diagonalActivity (fun _ : ι => 0) z = fun _ => Real.exp t := by
    funext i
    simp only [diagonalActivity, sub_zero, z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), pow_two, ← Real.exp_add]
    congr 1
    ring
  have hz : ∀ i : ι, 0 < diagonalActivity (fun _ => 0) z i := by rw [hQ]; exact fun _ => Real.exp_pos t
  have hRad := congrFun ((fockBrownMeasure_zeroField_rotationInvariant S hS).radialPotentialPressure_eq
    (fockBrownMeasure_ae_norm_le S hS (fun _ => 0))) t
  change 2 * measureLogPotential (fockBrownMeasure S hS (fun _ => 0)) z = _ at hRad
  rw [fockBrownMeasure_potential_eq_dyson S hS (fun _ => 0) z hz] at hRad
  simp only [hQ] at hRad
  rw [← hRad]
  unfold finiteRadialDysonPressure logActivityDysonPotential
  ring

theorem radialLogPressure_log_hasRightDeriv (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) {q : ℝ} (hq : 0 < q) :
    HasDerivWithinAt (fun r => radialLogPressure ν (Real.log r))
      (squaredRadiusDistribution ν q / q) (Set.Ici q) q := by
  have hH := radialLogPressure_hasRightDeriv ν hLog (Real.log q)
  simp only [Real.exp_log hq] at hH
  have hh := hH.comp q (Real.hasDerivAt_log hq.ne').hasDerivWithinAt
    (fun r (hr : r ∈ Set.Ici q) => Real.log_le_log hq hr)
  simpa only [Function.comp_def, squaredRadiusDistribution, div_eq_mul_inv] using hh

theorem fockBrown_squaredRadiusPotential_eq_variational (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {q : ℝ} (hq : 0 < q) :
    radialLogPressure (fockBrownMeasure S hS (fun _ => 0)) (Real.log q) =
      zeroHeightRadialVariationalInfimum S q / Fintype.card ι := by
  rw [fockBrown_radialPressure_eq_finiteDyson]
  unfold finiteRadialDysonPressure logActivityDysonPotential
  simp only [Real.exp_log hq]
  rw [zeroHeightRadialVariationalInfimum_eq_dyson S hS hq]

theorem fockBrown_squaredRadiusPotential_concave (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ConcaveOn ℝ (Set.Ioi 0)
      (fun q => radialLogPressure (fockBrownMeasure S hS (fun _ => 0)) (Real.log q)) := by
  have hc := (zeroHeightRadialVariationalInfimum_concave S).smul
    (show 0 ≤ (Fintype.card ι : ℝ)⁻¹ by positivity)
  apply hc.congr
  intro q hq
  change (Fintype.card ι : ℝ)⁻¹ • zeroHeightRadialVariationalInfimum S q =
    radialLogPressure (fockBrownMeasure S hS (fun _ => 0)) (Real.log q)
  rw [fockBrown_squaredRadiusPotential_eq_variational S hS hq]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

theorem radial_ratio_antitone_of_squared_potential_concave (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (hConcave : ConcaveOn ℝ (Set.Ioi 0) (fun q => radialLogPressure ν (Real.log q))) :
    AntitoneOn (fun q => squaredRadiusDistribution ν q / q) (Set.Ioi 0) := by
  have hm := hConcave.neg.monotoneOn_rightDeriv
  simp only [interior_Ioi] at hm
  have hd (q : ℝ) (hq : 0 < q) :
      derivWithin (-(fun r => radialLogPressure ν (Real.log r))) (Set.Ioi q) q =
        -(squaredRadiusDistribution ν q / q) :=
    ((radialLogPressure_log_hasRightDeriv ν hLog hq).neg.mono Set.Ioi_subset_Ici_self).derivWithin
      (uniqueDiffWithinAt_Ioi q)
  intro p hp q hq hpq
  have hh := hm hp hq hpq
  change derivWithin (-(fun r => radialLogPressure ν (Real.log r))) (Set.Ioi p) p ≤
    derivWithin (-(fun r => radialLogPressure ν (Real.log r))) (Set.Ioi q) q at hh
  rw [hd p hp, hd q hq] at hh
  exact neg_le_neg_iff.mp hh

theorem fockBrown_squaredRadius_ratio_antitone (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    AntitoneOn (fun q => squaredRadiusDistribution (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ) q / q)
      (Set.Ioi 0) :=
  radial_ratio_antitone_of_squared_potential_concave _ (fockBrownMeasure_logMoment S hS (fun _ => 0))
    (fockBrown_squaredRadiusPotential_concave S hS)

end EllipticLaw.Section5
