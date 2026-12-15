module

public import EllipticLaw.Section4.DysonLogBoxContraction
public import EllipticLaw.Section4.SmoothContractingFixedPoint

/-! # Smoothness and strict derivative contraction of the finite Dyson log map -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev DysonRawParameters (ι : Type*) := Profile ι × (ι → ℝ) × ℝ

def rawDysonLogMap (p : DysonRawParameters ι) (a : Bool × ι → ℝ) : Bool × ι → ℝ :=
  dysonLogMap p.1 p.2.1 p.2.2 a

theorem contDiffAt_logReciprocalUpdate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q a b : X → ℝ} {x : X} (hq : ContDiffAt ℝ 1 q x) (ha : ContDiffAt ℝ 1 a x)
    (hb : ContDiffAt ℝ 1 b x) (hq0 : 0 ≤ q x) :
    ContDiffAt ℝ 1 (fun t => logReciprocalUpdate (q t) (a t) (b t)) x := by
  exact ((ha.exp.add (hq.mul hb.neg.exp)).log
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hq0 (Real.exp_pos _).le)).ne').neg

theorem rawDysonLogMap_contDiffAt (S : Profile ι) (q : ι → ℝ) {η : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) (a : Bool × ι → ℝ) :
    ContDiffAt ℝ 1 (fun z : DysonRawParameters ι × (Bool × ι → ℝ) => rawDysonLogMap z.1 z.2)
      ((S, q, η), a) := by
  have hG (i : ι) : ContDiffAt ℝ 1
      (fun z : DysonRawParameters ι × (Bool × ι → ℝ) => dysonLogG z.1.1 z.1.2.2 z.2 i) ((S, q, η), a) := by
    unfold dysonLogG dampedLogSum
    apply ContDiffAt.log
    · fun_prop
    · exact (add_pos_of_pos_of_nonneg hη
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le))).ne'
  have hL (i : ι) : ContDiffAt ℝ 1
      (fun z : DysonRawParameters ι × (Bool × ι → ℝ) => dysonLogL z.1.1 z.1.2.2 z.2 i) ((S, q, η), a) := by
    unfold dysonLogL dampedLogSum
    apply ContDiffAt.log
    · fun_prop
    · exact (add_pos_of_pos_of_nonneg hη
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (Real.exp_pos _).le))).ne'
  apply contDiffAt_pi.mpr
  rintro ⟨c, i⟩
  cases c
  · exact contDiffAt_logReciprocalUpdate (by fun_prop) (hG i) (hL i) (hq i)
  · exact contDiffAt_logReciprocalUpdate (by fun_prop) (hL i) (hG i) (hq i)

theorem PositiveDysonSolution.logMap_derivative_norm_lt_one {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    ‖fderiv ℝ (dysonLogMap S q η) D.logCoordinates‖ < 1 := by
  let a := D.logCoordinates
  let B := -Real.log η + 1
  let k : NNReal := ⟨dampedLogFactor η (dysonProfileMass S) B,
    dampedLogFactor_nonneg hη (dysonProfileMass_nonneg S hS)⟩
  have hbox (x : Bool × ι → ℝ) (hx : x ∈ Metric.ball a 1) (p : Bool × ι) : x p ≤ B := by
    have hd : |x p - a p| ≤ dist x a := dist_le_pi_dist x a p
    have ha := D.logCoordinates_mem hS hq hη p
    change a p ≤ -Real.log η at ha
    have h1 : dist x a < 1 := hx
    dsimp only [B]
    have hu := (abs_le.mp hd).2
    linarith
  have hlip : LipschitzOnWith k (dysonLogMap S q η) (Metric.ball a 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact dysonLogMap_dist_bound_of_upper S q hS hq hη x y (hbox x hx) (hbox y hy)
  have hn := norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds a (by norm_num : (0 : ℝ) < 1)) hlip
  exact hn.trans_lt (dampedLogFactor_lt_one hη (dysonProfileMass_nonneg S hS))

end EllipticLaw.Section4
