module

public import EllipticLaw.Section5.NormalizedRadialPressure

/-! # Realizing profiles for an arbitrary positive variance-sum bound -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def boundedRealizingProfile (ν : ProbabilityMeasure ℂ) (M : ℝ) (n : ℕ) : Profile (Fin (n + 1)) :=
  fun i j => M * realizingProfile (normalizedRadialLaw ν (Real.sqrt M)) n i j

theorem boundedRealizingProfile_bounds (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) (n : ℕ) :
    (∀ i j, 0 ≤ boundedRealizingProfile ν M n i j) ∧
      (∀ i j, boundedRealizingProfile ν M n i j ≤ M / (cycleWidth n : ℝ)) ∧
      (∀ i, (∑ j, boundedRealizingProfile ν M n i j) ≤ M) ∧
      (∀ j, (∑ i, boundedRealizingProfile ν M n i j) ≤ M) := by
  have ha := Real.sqrt_pos.mpr hM
  have hu := normalizedRadialLaw_unit_bound ν ha hBound
  have hr := normalizedRadialLaw_ratio ν ha hRatio
  have h := realizingProfile_bounds (normalizedRadialLaw ν (Real.sqrt M)) hu hr n
  refine ⟨fun i j => mul_nonneg hM.le (h.1 i j), ?_, ?_, ?_⟩
  · intro i j
    exact (mul_le_mul_of_nonneg_left (h.2.1 i j) hM.le).trans_eq (by ring)
  · intro i
    change (∑ j, M * realizingProfile _ n i j) ≤ M
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.2.2.1 i) hM.le).trans_eq (mul_one M)
  · intro j
    change (∑ i, M * realizingProfile _ n i j) ≤ M
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.2.2.2 j) hM.le).trans_eq (mul_one M)

def boundedRealizingProfileSequence (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    GeneralProfileSequence where
  S := boundedRealizingProfile ν M
  nonneg n := (boundedRealizingProfile_bounds ν hM hBound hRatio n).1

theorem boundedRealizingProfileSequence_vanishing (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    VanishingMaxEntry (boundedRealizingProfileSequence ν hM hBound hRatio) :=
  ⟨fun n => M / (cycleWidth n : ℝ), fun n => (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.1,
    (tendsto_natCast_atTop_atTop.comp cycleWidth_tendsto).const_div_atTop M⟩

theorem boundedRealizingProfileSequence_row_tails (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    HasLogarithmicRowTails (boundedRealizingProfileSequence ν hM hBound hRatio) := by
  apply bounded_average_variance_implies_row_tails _ hM.le
  intro n
  change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), boundedRealizingProfile ν M n i j) ≤ M * (n + 1 : ℝ)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (boundedRealizingProfile_bounds ν hM hBound hRatio n).2.2.1 i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm] using h

theorem boundedRealizingProfile_pressure_tendsto (ν : ProbabilityMeasure ℂ) {M : ℝ} (hM : 0 < M)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) (t : ℝ) :
    Tendsto (fun n => scalarPermanentPressure (boundedRealizingProfile ν M n) t)
      atTop (nhds (radialLogPressure ν t)) := by
  have ha := Real.sqrt_pos.mpr hM
  have hu := normalizedRadialLaw_unit_bound ν ha hBound
  have hr := normalizedRadialLaw_ratio ν ha hRatio
  have hLimit := (realizingProfile_pressure_tendsto (normalizedRadialLaw ν (Real.sqrt M)) hu hr
    (t - Real.log M)).const_add (Real.log M)
  have hTarget := normalizedRadialLaw_pressure ν ha hBound t
  rw [Real.sq_sqrt hM.le] at hTarget
  rw [← hTarget] at hLimit
  apply hLimit.congr'
  exact Eventually.of_forall (fun n => (scalarPermanentPressure_positive_scale
    (realizingProfile (normalizedRadialLaw ν (Real.sqrt M)) n)
    (realizingProfile_bounds _ hu hr n).1 hM t).symm)

end EllipticLaw.Section5
