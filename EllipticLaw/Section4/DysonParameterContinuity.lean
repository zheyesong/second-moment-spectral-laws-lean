module

public import EllipticLaw.Section4.DysonParameterSpace
public import EllipticLaw.Section4.FixedPointContinuity
public import EllipticLaw.Section4.DysonLogBoxContraction

/-! # Joint continuity of the constructed finite Dyson solution -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dysonParameter_entry_continuous (i j : ι) :
    Continuous (fun p : DysonParameterSpace ι => p.profile i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp dysonParameter_profile_continuous)

theorem dysonParameter_activity_entry_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => p.activities i) :=
  (continuous_apply i).comp dysonParameter_activity_continuous

theorem dysonParameter_mass_continuous :
    Continuous (fun p : DysonParameterSpace ι => dysonProfileMass p.profile) :=
  continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => dysonParameter_entry_continuous i j))

theorem dysonParameter_logG_continuous (a : Bool × ι → ℝ) (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => dysonLogG p.profile p.height a i) := by
  have hc : Continuous (fun p : DysonParameterSpace ι =>
      p.height + ∑ j, p.profile i j * Real.exp (a (true, j))) :=
    dysonParameter_height_continuous.add (continuous_finset_sum _ (fun j _ =>
      (dysonParameter_entry_continuous i j).mul continuous_const))
  exact hc.log (fun p => (add_pos_of_pos_of_nonneg p.height_pos
    (Finset.sum_nonneg (fun j _ => mul_nonneg (p.profile_nonneg i j) (Real.exp_pos _).le))).ne')

theorem dysonParameter_logL_continuous (a : Bool × ι → ℝ) (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => dysonLogL p.profile p.height a i) := by
  have hc : Continuous (fun p : DysonParameterSpace ι =>
      p.height + ∑ j, p.profile j i * Real.exp (a (false, j))) :=
    dysonParameter_height_continuous.add (continuous_finset_sum _ (fun j _ =>
      (dysonParameter_entry_continuous j i).mul continuous_const))
  exact hc.log (fun p => (add_pos_of_pos_of_nonneg p.height_pos
    (Finset.sum_nonneg (fun j _ => mul_nonneg (p.profile_nonneg j i) (Real.exp_pos _).le))).ne')

theorem continuous_logReciprocalUpdate {X : Type*} [TopologicalSpace X] {q a b : X → ℝ}
    (hq : Continuous q) (ha : Continuous a) (hb : Continuous b) (hq0 : ∀ x, 0 ≤ q x) :
    Continuous (fun x => logReciprocalUpdate (q x) (a x) (b x)) := by
  change Continuous (fun x => -Real.log (Real.exp (a x) + q x * Real.exp (-b x)))
  exact (((Real.continuous_exp.comp ha).add (hq.mul (Real.continuous_exp.comp hb.neg))).log (fun x =>
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (hq0 x) (Real.exp_pos _).le)).ne')).neg

theorem dysonParameter_logMap_continuous (a : Bool × ι → ℝ) :
    Continuous (fun p : DysonParameterSpace ι => dysonLogMap p.profile p.activities p.height a) := by
  apply continuous_pi_iff.mpr
  rintro ⟨c, i⟩
  cases c
  · exact continuous_logReciprocalUpdate (dysonParameter_activity_entry_continuous i)
      (dysonParameter_logG_continuous a i) (dysonParameter_logL_continuous a i) (fun p => p.activities_nonneg i)
  · exact continuous_logReciprocalUpdate (dysonParameter_activity_entry_continuous i)
      (dysonParameter_logL_continuous a i) (dysonParameter_logG_continuous a i) (fun p => p.activities_nonneg i)

theorem dysonParameter_logFactor_continuous (B : ℝ) :
    Continuous (fun p : DysonParameterSpace ι => dampedLogFactor p.height (dysonProfileMass p.profile) B) := by
  have hm : Continuous (fun p : DysonParameterSpace ι => dysonProfileMass p.profile * Real.exp B) :=
    dysonParameter_mass_continuous.mul continuous_const
  exact hm.div (dysonParameter_height_continuous.add hm) (fun p =>
    (add_pos_of_pos_of_nonneg p.height_pos
      (mul_nonneg (dysonProfileMass_nonneg p.profile p.profile_nonneg) (Real.exp_pos B).le)).ne')

set_option maxHeartbeats 1200000 in
theorem dysonParameter_logs_continuous : Continuous (DysonParameterSpace.logs (ι := ι)) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let B := -Real.log (p₀.height / 2)
  let k := fun p : DysonParameterSpace ι => dampedLogFactor p.height (dysonProfileMass p.profile) B
  have hhalf : 0 < p₀.height / 2 := by linarith [p₀.height_pos]
  have hbase (a : Bool × ι) : p₀.logs a ≤ B := by
    have hl := Real.log_le_log hhalf (by linarith [p₀.height_pos] : p₀.height / 2 ≤ p₀.height)
    exact (p₀.logs_upper a).trans (neg_le_neg hl)
  have hheight : ∀ᶠ p : DysonParameterSpace ι in nhds p₀, p₀.height / 2 < p.height :=
    dysonParameter_height_continuous.continuousAt.tendsto.eventually
      (lt_mem_nhds (by linarith [p₀.height_pos] : p₀.height / 2 < p₀.height))
  have hres : Tendsto (fun p : DysonParameterSpace ι =>
      dist (dysonLogMap p.profile p.activities p.height p₀.logs) p₀.logs) (nhds p₀) (nhds 0) := by
    have hh : Tendsto (fun p : DysonParameterSpace ι =>
        dist (dysonLogMap p.profile p.activities p.height p₀.logs) p₀.logs) (nhds p₀)
        (nhds (dist (dysonLogMap p₀.profile p₀.activities p₀.height p₀.logs) p₀.logs)) :=
      ((dysonParameter_logMap_continuous p₀.logs).continuousAt (x := p₀)).tendsto.dist
        (tendsto_const_nhds (x := p₀.logs))
    simpa only [p₀.logs_fixed, dist_self] using hh
  have hk₀ : k p₀ < 1 := dampedLogFactor_lt_one p₀.height_pos
    (dysonProfileMass_nonneg p₀.profile p₀.profile_nonneg)
  have hk : Tendsto k (nhds p₀) (nhds (k p₀)) :=
    (dysonParameter_logFactor_continuous B).continuousAt.tendsto
  have hfixed : ∀ᶠ p : DysonParameterSpace ι in nhds p₀,
      dysonLogMap p.profile p.activities p.height p.logs = p.logs :=
    Filter.Eventually.of_forall (fun p => p.logs_fixed)
  have hcontract : ∀ᶠ p : DysonParameterSpace ι in nhds p₀,
      dist (dysonLogMap p.profile p.activities p.height p.logs)
        (dysonLogMap p.profile p.activities p.height p₀.logs) ≤ k p * dist p.logs p₀.logs := by
    filter_upwards [hheight] with p hp
    apply dysonLogMap_dist_bound_of_upper p.profile p.activities p.profile_nonneg p.activities_nonneg p.height_pos
      p.logs p₀.logs _ hbase
    intro a
    exact (p.logs_upper a).trans (neg_le_neg (Real.log_le_log hhalf hp.le))
  change Tendsto (fun p : DysonParameterSpace ι => p.logs) (nhds p₀) (nhds p₀.logs)
  exact tendsto_fixed_points_of_residual (l := nhds p₀) (k₀ := k p₀)
    (fun p : DysonParameterSpace ι => dysonLogMap p.profile p.activities p.height)
    DysonParameterSpace.logs p₀.logs k hk₀ hk hres hfixed hcontract

theorem dysonParameter_u_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => p.solution.u i) := by
  have hh := Real.continuous_exp.comp ((continuous_apply (false, i)).comp dysonParameter_logs_continuous)
  change Continuous (fun p : DysonParameterSpace ι => Real.exp (p.logs (false, i))) at hh
  have he : (fun p : DysonParameterSpace ι => Real.exp (p.logs (false, i))) = fun p => p.solution.u i := by
    funext p
    exact Real.exp_log (p.solution.u_pos i)
  rwa [he] at hh

theorem dysonParameter_v_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => p.solution.v i) := by
  have hh := Real.continuous_exp.comp ((continuous_apply (true, i)).comp dysonParameter_logs_continuous)
  change Continuous (fun p : DysonParameterSpace ι => Real.exp (p.logs (true, i))) at hh
  have he : (fun p : DysonParameterSpace ι => Real.exp (p.logs (true, i))) = fun p => p.solution.v i := by
    funext p
    exact Real.exp_log (p.solution.v_pos i)
  rwa [he] at hh

end EllipticLaw.Section4
