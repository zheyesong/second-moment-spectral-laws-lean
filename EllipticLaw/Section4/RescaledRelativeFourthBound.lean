module

public import EllipticLaw.Section4.AffineMomentRescaling
public import EllipticLaw.Section4.RescaledCenterIntegrals

/-! # The relative fourth-moment bound after arbitrary variance rescaling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phaseRelativeFourthMoment_rescaled_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (r c : ι → ℝ) {M ε : ℝ} (hN : 0 < Fintype.card ι) (hM : 0 < M)
    (hrow : ∀ i, ∑ j, rescaleProfile S r c i j ≤ M)
    (hcol : ∀ j, ∑ i, rescaleProfile S r c i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, rescaleProfile S r c i j ≤ M * ε)
    {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    0 ≤ phaseRelativeFourthMoment L w S a z ∧
      phaseRelativeFourthMoment L w S a z ≤ Real.log 3 / (J : ℝ) +
        2 * rescaledCenterLogPenalty M a r c z / m + fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) J m * ε := by
  have hb (i : ι) : rescaledOffset r c (fun i => z - a i) i ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (sub_ne_zero.mpr (hz i))
  have hh := affinePhase_relative_fourth_bound L hR hThird w (rescaleProfile S r c)
    (rescaledOffset r c (fun i => z - a i)) (rescaleProfile_nonneg S hS r c) hb
    hN hM hrow hcol hε hε1 hentry hJ hm
  rw [phaseRelativeFourthMoment_rescaling L w S a z hS r c]
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  simp_rw [rescaledOffset_norm_square]
  unfold rescaledCenterLogPenalty fourthCycleCoefficient
  ring

theorem phaseRelativeFourthMoment_rescaled_ae_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (r c : ι → ℝ) {M ε : ℝ} (hN : 0 < Fintype.card ι) (hM : 0 < M)
    (hrow : ∀ i, ∑ j, rescaleProfile S r c i j ≤ M)
    (hcol : ∀ j, ∑ i, rescaleProfile S r c i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, rescaleProfile S r c i j ≤ M * ε)
    {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) :
    ∀ᵐ z ∂(volume : Measure ℂ), 0 ≤ phaseRelativeFourthMoment L w S a z ∧
      phaseRelativeFourthMoment L w S a z ≤ Real.log 3 / (J : ℝ) +
        2 * rescaledCenterLogPenalty M a r c z / m + fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) J m * ε := by
  have hz : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ a i :=
    ae_all_iff.mpr (fun i => Measure.ae_ne (volume : Measure ℂ) (a i))
  filter_upwards [hz] with z hz
  exact phaseRelativeFourthMoment_rescaled_bound L hR hThird w S a hS r c hN hM hrow hcol hε hε1 hentry hJ hm hz

end EllipticLaw.Section4
