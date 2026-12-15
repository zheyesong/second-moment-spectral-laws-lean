module

public import EllipticLaw.Section5.CycleDimensions
public import EllipticLaw.Section5.ScalarPressureReindex

/-! # A realizing variance profile in every positive dimension -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev PaddedCycleIndex (n : ℕ) :=
  (Fin (cycleLength n + 1) × Fin (cycleWidth n)) ⊕ Fin (cyclePadding n)

theorem paddedCycleIndex_card (n : ℕ) : Fintype.card (PaddedCycleIndex n) = n + 1 := by
  simp only [PaddedCycleIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact cycle_dimension_identity n

def paddedCycleEquiv (n : ℕ) : Fin (n + 1) ≃ PaddedCycleIndex n :=
  (Fintype.equivFinOfCardEq (paddedCycleIndex_card n)).symm

def paddedCycleProfile (ν : ProbabilityMeasure ℂ) (n : ℕ) : Profile (PaddedCycleIndex n) :=
  zeroPaddedProfile (realizingCycleProfile (m := cycleWidth n) ν (cycleLength n))

def realizingProfile (ν : ProbabilityMeasure ℂ) (n : ℕ) : Profile (Fin (n + 1)) :=
  fun i j => paddedCycleProfile ν n (paddedCycleEquiv n i) (paddedCycleEquiv n j)

theorem realizingProfile_bounds (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) (n : ℕ) :
    (∀ i j, 0 ≤ realizingProfile ν n i j) ∧
      (∀ i j, realizingProfile ν n i j ≤ 1 / (cycleWidth n : ℝ)) ∧
      (∀ i, (∑ j, realizingProfile ν n i j) ≤ 1) ∧
      (∀ j, (∑ i, realizingProfile ν n i j) ≤ 1) := by
  have h := realizingCycleProfile_bounds (m := cycleWidth n) ν hBound hRatio (cycleLength n)
  refine ⟨fun i j => zeroPaddedProfile_nonneg _ h.1 _ _,
    fun i j => zeroPaddedProfile_entry_bound _ (by positivity) h.2.1 _ _, ?_, ?_⟩
  · intro i
    calc
      _ = ∑ j : PaddedCycleIndex n, paddedCycleProfile ν n (paddedCycleEquiv n i) j :=
        Equiv.sum_comp (paddedCycleEquiv n) _
      _ ≤ 1 := zeroPaddedProfile_row_bound _ zero_le_one h.2.2.1 _
  · intro j
    calc
      _ = ∑ i : PaddedCycleIndex n, paddedCycleProfile ν n i (paddedCycleEquiv n j) :=
        Equiv.sum_comp (paddedCycleEquiv n) _
      _ ≤ 1 := zeroPaddedProfile_column_bound _ zero_le_one h.2.2.2 _

def realizingProfileSequence (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    GeneralProfileSequence where
  S := realizingProfile ν
  nonneg n := (realizingProfile_bounds ν hBound hRatio n).1

theorem realizingProfileSequence_vanishing (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    VanishingMaxEntry (realizingProfileSequence ν hBound hRatio) :=
  ⟨fun n => 1 / (cycleWidth n : ℝ), fun n => (realizingProfile_bounds ν hBound hRatio n).2.1,
    (tendsto_natCast_atTop_atTop.comp cycleWidth_tendsto).const_div_atTop 1⟩

theorem realizingProfileSequence_row_tails (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0)) :
    HasLogarithmicRowTails (realizingProfileSequence ν hBound hRatio) := by
  apply bounded_average_variance_implies_row_tails _ zero_le_one
  intro n
  change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), realizingProfile ν n i j) ≤ 1 * (n + 1 : ℝ)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (realizingProfile_bounds ν hBound hRatio n).2.2.1 i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, Nat.cast_add, Nat.cast_one, rowVarianceSum] using h

end EllipticLaw.Section5
