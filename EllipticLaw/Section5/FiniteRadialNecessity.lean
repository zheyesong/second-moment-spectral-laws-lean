module

public import EllipticLaw.Section5.BrownSquaredRadiusPotential
public import EllipticLaw.Section5.RadialAdmissibilityRegularity

/-! # The finite-profile necessity bounds underlying Theorem 5.3 -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrown_squaredRadiusDistribution_eq_one_of_row_bound (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {q : ℝ} (hq : 0 < q) (hRows : ∀ i, (∑ j, S i j) ≤ q) :
    squaredRadiusDistribution (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ) q = 1 := by
  have hEq (t : ℝ) (ht : t ∈ Set.Ici (Real.log q)) :
      radialLogPressure (fockBrownMeasure S hS (fun _ => 0)) t = t := by
    rw [fockBrown_radialPressure_eq_finiteDyson]
    apply finiteRadialDysonPressure_exterior
    intro i
    exact (hRows i).trans (by simpa only [Real.exp_log hq] using Real.exp_le_exp.mpr ht)
  have hd : HasDerivWithinAt (radialLogPressure (fockBrownMeasure S hS (fun _ => 0)))
      1 (Set.Ici (Real.log q)) (Real.log q) := by
    apply (hasDerivAt_id (Real.log q)).hasDerivWithinAt.congr
    · exact hEq
    · exact hEq _ le_rfl
  unfold squaredRadiusDistribution
  rw [squared_radius_distribution_eq_rightDeriv _ (fockBrownMeasure_logMoment S hS (fun _ => 0)) hq]
  exact hd.derivWithin (uniqueDiffWithinAt_Ici _)

theorem fockBrown_ae_norm_le_sqrt_of_row_bound (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {M : ℝ} (hM : 0 < M) (hRows : ∀ i, (∑ j, S i j) ≤ M) :
    ∀ᵐ z ∂(fockBrownMeasure S hS (fun _ => 0) : Measure ℂ), ‖z‖ ≤ Real.sqrt M := by
  let ν : Measure ℂ := fockBrownMeasure S hS (fun _ => 0)
  let E := {z : ℂ | ‖z‖ ^ 2 ≤ M}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hMass : ν.real E = 1 := fockBrown_squaredRadiusDistribution_eq_one_of_row_bound S hS hM hRows
  have hZero : ν.real Eᶜ = 0 := by rw [probReal_compl_eq_one_sub hE, hMass, sub_self]
  have hAe : ∀ᵐ z ∂ν, z ∈ E := mem_ae_iff.mpr ((measureReal_eq_zero_iff).mp hZero)
  filter_upwards [hAe] with z hz
  change ‖z‖ ^ 2 ≤ M at hz
  nlinarith [Real.sq_sqrt hM.le, Real.sqrt_nonneg M, norm_nonneg z]

theorem fockBrown_finite_radial_necessity (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {M : ℝ} (hM : 0 < M) (hRows : ∀ i, (∑ j, S i j) ≤ M) :
    RotationInvariant (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ) ∧
      (∀ᵐ z ∂(fockBrownMeasure S hS (fun _ => 0) : Measure ℂ), ‖z‖ ≤ Real.sqrt M) ∧
      AntitoneOn (fun q => squaredRadiusDistribution (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ) q / q)
        (Set.Ioi 0) :=
  ⟨fockBrownMeasure_zeroField_rotationInvariant S hS,
    fockBrown_ae_norm_le_sqrt_of_row_bound S hS hM hRows,
    fockBrown_squaredRadius_ratio_antitone S hS⟩

theorem fockBrown_squaredRadiusDistribution_continuousAt_positive (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (squaredRadiusDistribution (fockBrownMeasure S hS (fun _ => 0) : Measure ℂ)) q :=
  radial_admissibility_cdf_continuous _ (fockBrown_squaredRadius_ratio_antitone S hS) hq

end EllipticLaw.Section5
