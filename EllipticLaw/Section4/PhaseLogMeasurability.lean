module

public import EllipticLaw.Section4.PhaseRowAffine

/-! # Joint measurability of phase-polynomial logarithms and their means -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizedPhaseLog (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (z : ℂ) : ℝ :=
  Real.log ‖(phasePolynomial w a Y).eval z‖ / Fintype.card ι

theorem phasePolynomial_eval_joint_continuous (w : PermutationPhases ι) (a : ι → ℂ) :
    Continuous (fun p : Matrix ι ι ℂ × ℂ => (phasePolynomial w a p.1).eval p.2) := by
  simp_rw [phasePolynomial_eval]
  unfold phaseSum shiftedMatrix
  apply continuous_finset_sum
  intro σ _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro i _
  change Continuous (fun p : Matrix ι ι ℂ × ℂ => (if i = σ i then p.2 else 0) -
    (if i = σ i then a i else 0) - p.1 i (σ i))
  split_ifs <;> fun_prop

theorem normalizedPhaseLog_joint_measurable (w : PermutationPhases ι) (a : ι → ℂ) :
    Measurable (fun p : Matrix ι ι ℂ × ℂ => normalizedPhaseLog w a p.1 p.2) :=
  ((phasePolynomial_eval_joint_continuous w a).measurable.norm.log).div_const _

theorem normalizedPhaseLog_random_joint_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : PermutationPhases ι) (a : ι → ℂ) {X : Ω → Matrix ι ι ℂ} (hX : Measurable X) :
    Measurable (fun p : Ω × ℂ => normalizedPhaseLog w a (X p.1) p.2) := by
  exact (normalizedPhaseLog_joint_measurable w a).comp
    ((hX.comp measurable_fst).prodMk measurable_snd)

theorem randomMatrix_continuous (S : Profile ι) : Continuous (randomMatrix S) := by
  unfold randomMatrix
  fun_prop

theorem normalizedPhaseLog_canonical_mean_measurable (L : CenteredUnitLaw)
    (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) :
    Measurable (fun z => ∫ x, normalizedPhaseLog w a (randomMatrix S x) z ∂sampleMeasure L ι) :=
  (normalizedPhaseLog_random_joint_measurable w a (randomMatrix_continuous S).measurable).stronglyMeasurable.integral_prod_left'.measurable

end EllipticLaw.Section4
