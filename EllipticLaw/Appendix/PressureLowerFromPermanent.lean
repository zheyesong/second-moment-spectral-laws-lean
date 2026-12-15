module

public import EllipticLaw.Appendix.MatchingSubsetPressureLower
public import EllipticLaw.Appendix.MatchingFullPressureLower
public import EllipticLaw.Appendix.EllipticPotentialFormula

/-! # Lemma 3.4: the Gaussian pressure lower bound from proved permanent capacity -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matchingPartition_subset_pressure_lower
    (S : ProfileSequence) (p : unitInterval) (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : ℂ) (hz : z ∉ focalSegment ρ) :
    AsymptoticLower (fun n => Real.log (matchingPartition (S.S n) (ρ:ℂ) z)/(n+1:ℝ))
      (-1+(p:ℝ)-(p:ℝ)*Real.log (p:ℝ)+2*(p:ℝ)*semicirclePotential (ρ*p) z) := by
  have hRepair := diagonalRepair_pressure_difference_tendsto S ρ hρ hz
  have hLower := repaired_matchingPartition_subset_pressure_lower S p hp hp1 hρ hρ1 z hz
  have hTarget : binaryEntropy p+(1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)+2*(p:ℝ)*semicirclePotential (ρ*p) z =
      -1+(p:ℝ)-(p:ℝ)*Real.log (p:ℝ)+2*(p:ℝ)*semicirclePotential (ρ*p) z := by
    unfold binaryEntropy
    ring
  rw [hTarget] at hLower
  intro ε hε
  filter_upwards [hLower (ε/2) (by positivity),
    (tendsto_order.mp hRepair).2 (ε/2) (by positivity)] with n hn hCost
  have hAlg : (Real.log (matchingPartition (addDiagonal (S.S n) (fun _ => S.epsilon n)) (ρ:ℂ) z)-
      Real.log (matchingPartition (S.S n) (ρ:ℂ) z))/(n+1:ℝ) =
      Real.log (matchingPartition (addDiagonal (S.S n) (fun _ => S.epsilon n)) (ρ:ℂ) z)/(n+1:ℝ)-
      Real.log (matchingPartition (S.S n) (ρ:ℂ) z)/(n+1:ℝ) := by ring
  rw [hAlg] at hCost
  linarith

theorem matchingPartition_ellipse_exterior_pressure_lower (S : ProfileSequence) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) (hOutside : 1 ≤ samplingFraction ρ z) :
    AsymptoticLower (fun n => Real.log (matchingPartition (S.S n) (ρ:ℂ) z)/(n+1:ℝ))
      (2*horizontalEllipticPotential ρ z) := by
  have hz : z ∉ focalSegment ρ := by
    intro hz
    have hIn := focalSegment_subset_ellipse hρ hρ1 hz
    exact not_lt_of_ge hOutside hIn
  rw [horizontalEllipticPotential_exterior_formula hρ hρ1 hOutside]
  exact matchingPartition_full_pressure_lower S hρ hρ1.le z hz

theorem gaussianPressureLower_proved
    (S : ProfileSequence) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Obligations.GaussianPressureLower S ρ := by
  intro z hz
  by_cases hInside : samplingFraction ρ z < 1
  · let p : unitInterval := ⟨samplingFraction ρ z,⟨samplingFraction_nonneg ρ z,hInside.le⟩⟩
    have hz0 : z ≠ 0 := by
      intro he
      apply hz
      rw [he]
      exact ⟨rfl,by change -(2*Real.sqrt ρ) ≤ 0; nlinarith [Real.sqrt_nonneg ρ],
        by change 0 ≤ 2*Real.sqrt ρ; positivity⟩
    have hp : 0 < (p:ℝ) := samplingFraction_pos hρ hρ1 hz0
    have hp1 : (p:ℝ) < 1 := hInside
    have hh := matchingPartition_subset_pressure_lower S p hp hp1 hρ hρ1.le z hz
    have hOpt := optimal_sampling_semicircle_potential_identity hρ hρ1 hz0
    rw [horizontalEllipticPotential_interior_formula hρ hρ1 hInside]
    exact hOpt ▸ hh
  · exact matchingPartition_ellipse_exterior_pressure_lower S hρ hρ1 z (le_of_not_gt hInside)

/-- Compatibility wrapper for the earlier conditional interface. The stronger
permanent hypothesis is no longer used by the pressure proof. -/
theorem gaussianPressureLower_of_supportedPermanent (_hPerm : SupportedPermanentLower)
    (S : ProfileSequence) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Obligations.GaussianPressureLower S ρ := gaussianPressureLower_proved S hρ hρ1

end EllipticLaw
