module

public import EllipticLaw.Section4.AffineRelativeFourthBound
public import EllipticLaw.Section4.PhaseLogMeasurability
public import EllipticLaw.Section4.PlanarCenterAverages
public import EllipticLaw.Section4.PlanarActivityAverage

/-! # Measurable relative fourth moments and the pointwise center bound -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseFourthMoment (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) : ℝ := ∫ x, ‖randomPolynomialValue w S a z x‖ ^ 4 ∂sampleMeasure L ι

def phaseRelativeFourthMoment (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) : ℝ :=
  momentRatio (Fintype.card ι) (Matrix.permanent (activityMatrix S (diagonalActivity a z))) (phaseFourthMoment L w S a z)

theorem phaseFourthMoment_measurable (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) : Measurable (phaseFourthMoment L w S a) := by
  have hm : Measurable (fun p : SampleSpace ι × ℂ => randomPolynomialValue w S a p.2 p.1) :=
    (phasePolynomial_eval_joint_continuous w a).measurable.comp
      (((randomMatrix_continuous S).measurable.comp measurable_fst).prodMk measurable_snd)
  exact (hm.norm.pow_const 4).stronglyMeasurable.integral_prod_left'.measurable

theorem phaseRelativeFourthMoment_measurable (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) : Measurable (phaseRelativeFourthMoment L w S a) := by
  have hM : Measurable (fun z => Matrix.permanent (activityMatrix S (diagonalActivity a z))) := by
    unfold activityMatrix Matrix.permanent diagonalActivity
    fun_prop
  exact (((phaseFourthMoment_measurable L w S a).div (hM.pow_const 2)).log).div_const _

def fourthCycleCoefficient (k : ℝ) (J m : ℕ) : ℝ := (max 3 k) ^ m * (2 * k - 1 + 2 * 2 ^ J) / (m : ℝ)

theorem fourthCycleCoefficient_nonneg {k : ℝ} (hk : 1 ≤ k) (J m : ℕ) :
    0 ≤ fourthCycleCoefficient k J m := by
  have hp : 0 ≤ max 3 k := le_trans (by norm_num : (0 : ℝ) ≤ 3) (le_max_left 3 k)
  have hk' : 0 ≤ 2 * k - 1 := by linarith
  unfold fourthCycleCoefficient
  positivity

theorem phaseRelativeFourthMoment_pointwise_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    {M ε : ℝ} (hN : 0 < Fintype.card ι) (hM : 0 < M)
    (hrow : ∀ i, ∑ j, S i j ≤ M) (hcol : ∀ j, ∑ i, S i j ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hentry : ∀ i j, S i j ≤ M * ε)
    {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    0 ≤ phaseRelativeFourthMoment L w S a z ∧
      phaseRelativeFourthMoment L w S a z ≤ Real.log 3 / (J : ℝ) +
        2 * averageCenterLogPenalty M a z / m + fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) J m * ε := by
  have hh := affinePhase_relative_fourth_bound L hR hThird w S (fun i => z - a i) hS
    (fun i => sub_ne_zero.mpr (hz i)) hN hM hrow hcol hε hε1 hentry hJ hm
  dsimp only at hh
  simp_rw [← randomPolynomialValue_eq_affinePhase] at hh
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  unfold averageCenterLogPenalty centerLogPenalty fourthCycleCoefficient
  ring

end EllipticLaw.Section4
