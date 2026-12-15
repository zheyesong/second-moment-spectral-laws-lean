module

public import EllipticLaw.Section4.IndependentFourthBound
public import EllipticLaw.Section4.BoundedPhaseMoments

/-! # The affine-entry phase value is the actual Section 4 polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem randomPolynomialValue_eq_affinePhase (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (z : ℂ) (x : SampleSpace ι) :
    randomPolynomialValue w S a z x = independentPhaseValue w (affineEntryFamily S (fun i => z - a i)) x := by
  rw [randomPolynomialValue_eq_sum]
  unfold independentPhaseValue phaseSum
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold rowEntry affineEntryFamily
  ring

theorem affinePhase_eq_randomPolynomialValue (w : PermutationPhases ι)
    (S : Profile ι) (b : ι → ℂ) (x : SampleSpace ι) :
    independentPhaseValue w (affineEntryFamily S b) x = randomPolynomialValue w S (fun i => -b i) 0 x := by
  rw [randomPolynomialValue_eq_affinePhase]
  simp only [sub_neg_eq_add, zero_add]

theorem affinePhase_secondMoment_integrable (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (b : ι → ℂ) :
    Integrable (fun x => ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 2) (sampleMeasure L ι) := by
  simp_rw [affinePhase_eq_randomPolynomialValue]
  exact randomPolynomialValue_square_integrable L w S _ _

theorem affinePhase_secondMoment (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (b : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) :
    (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 2 ∂sampleMeasure L ι) =
      Matrix.permanent (activityMatrix S (fun i => ‖b i‖ ^ 2)) := by
  simp_rw [affinePhase_eq_randomPolynomialValue]
  have hq : diagonalActivity (fun i => -b i) 0 = (fun i => ‖b i‖ ^ 2) := by
    funext i
    simp only [diagonalActivity, sub_neg_eq_add, zero_add]
  have hh := secondMoment_eq_permanent L w S hS (fun i => -b i) 0
  rw [hq] at hh
  exact hh

theorem affinePhase_fourthMoment_integrable (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R) (w : PermutationPhases ι) (S : Profile ι) (b : ι → ℂ) :
    Integrable (fun x => ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4) (sampleMeasure L ι) := by
  simp_rw [affinePhase_eq_randomPolynomialValue]
  exact randomPolynomialValue_norm_power_integrable L hR w S _ _ 4

theorem affinePhase_second_square_le_fourth (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R) (w : PermutationPhases ι) (S : Profile ι) (b : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    Matrix.permanent (activityMatrix S (fun i => ‖b i‖ ^ 2)) ^ 2 ≤
      ∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι := by
  have hi := affinePhase_fourthMoment_integrable L hR w S b
  have hh := integral_square_le_mass_mul_square_integral (sampleMeasure L ι)
    (affinePhase_secondMoment_integrable L w S b)
    (show Integrable (fun x => (‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 2) ^ 2) (sampleMeasure L ι) by
      simpa only [← pow_mul] using! hi)
  simpa only [affinePhase_secondMoment L w S b hS, probReal_univ, one_mul, ← pow_mul] using! hh

end EllipticLaw.Section4
