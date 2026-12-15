module

public import EllipticLaw.Section4.PhaseAffineCorrespondence
public import EllipticLaw.Section4.GibbsRowScaling
public import EllipticLaw.Section4.ReferenceCycleEstimate

/-! # The actual relative fourth moment is bounded by the normalized cycle sum -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affinePhase_momentRatio_cycle_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (b : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (hb : ∀ i, b i ≠ 0) {M : ℝ} (hM : 0 < M) :
    let q := fun i => ‖b i‖ ^ 2
    let V := activityMatrix S q
    let F := ∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι
    let κ := referenceFourthProfile S q (∫ u, ‖u‖ ^ 4 ∂L.law)
    let T := referenceSecondProfile S q M
    let hT := referenceSecondProfile_nonneg S q hS (fun i => sq_nonneg _) hM
    let hZ := referenceSecondProfile_permanent_pos S q hS (fun i => sq_pos_of_pos (norm_pos_iff.mpr (hb i))) hM
    0 ≤ momentRatio (Fintype.card ι) (Matrix.permanent V) F ∧
      momentRatio (Fintype.card ι) (Matrix.permanent V) F ≤
        Real.log (pairCycleExpectation T hT hZ κ) / Fintype.card ι := by
  intro q V F κ T hT hZ
  have hq (i : ι) : 0 < q i := sq_pos_of_pos (norm_pos_iff.mpr (hb i))
  have hV : ∀ i j, 0 ≤ V i j := activityMatrix_nonneg S q hS (fun i => (hq i).le)
  have hZV : 0 < Matrix.permanent V := activity_permanent_pos S q hS hq
  have hScale := pairCycleExpectation_row_scaling V T κ (fun i => (M + q i)⁻¹)
    hV hT hZV hZ (fun i => inv_pos.mpr (add_pos hM (hq i)))
    (referenceSecondProfile_row_scaling S q M)
  have hDom : F ≤ Matrix.permanent V ^ 2 * pairCycleExpectation V hV hZV κ :=
    affinePhase_fourth_bound L hR hThird w S b hS hb
  rw [← hScale] at hDom
  have hSq := affinePhase_second_square_le_fourth L hR w S b hS
  have hSqPos : 0 < Matrix.permanent V ^ 2 := sq_pos_of_pos hZV
  have hRatioOne : 1 ≤ F / Matrix.permanent V ^ 2 :=
    (le_div_iff₀ hSqPos).mpr (by simpa only [one_mul] using hSq)
  have hRatioUpper : F / Matrix.permanent V ^ 2 ≤ pairCycleExpectation T hT hZ κ :=
    (div_le_iff₀ hSqPos).mpr (by simpa only [mul_comm] using hDom)
  constructor
  · exact div_nonneg (Real.log_nonneg hRatioOne) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le hRatioOne) hRatioUpper) (Nat.cast_nonneg _)

theorem affinePhase_relative_fourth_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (b : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (hb : ∀ i, b i ≠ 0)
    {M ε : ℝ} (hN : 0 < Fintype.card ι) (hM : 0 < M)
    (hrow : ∀ i, ∑ j, S i j ≤ M) (hcol : ∀ j, ∑ i, S i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, S i j ≤ M * ε)
    {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) :
    let k := ∫ u, ‖u‖ ^ 4 ∂L.law
    let r := momentRatio (Fintype.card ι) (Matrix.permanent (activityMatrix S (fun i => ‖b i‖ ^ 2)))
      (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι)
    0 ≤ r ∧ r ≤ Real.log 3 / (J : ℝ) +
      ((2 * ∑ i, Real.log (1 + M / ‖b i‖ ^ 2)) / Fintype.card ι) / m +
      (max 3 k) ^ m * (2 * k - 1 + 2 * 2 ^ J) * ε / m := by
  intro k r
  have hh := affinePhase_momentRatio_cycle_bound L hR hThird w S b hS hb hM
  have hbnd := reference_cycle_normalized_bound S (fun i => ‖b i‖ ^ 2) hS hN
    (fun i => sq_pos_of_pos (norm_pos_iff.mpr (hb i))) hM (L.fourthMoment_one_le hR) hrow hcol hε hε1 hentry hJ hm
  exact ⟨hh.1, hh.2.trans hbnd.2⟩

end EllipticLaw.Section4
