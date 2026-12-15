module

public import EllipticLaw.Section4.PhasePressureComparison
public import EllipticLaw.Section4.PhaseLogConcentration
public import EllipticLaw.Section4.PhaseMomentFunctions
public import EllipticLaw.Section4.UniformRelativeFourthLimit
public import EllipticLaw.Section4.PlanarPermanentIntegrability
public import EllipticLaw.Section4.FiniteIntegralSqrt
public import EllipticLaw.Appendix.NonnegativeFiberBounds

/-! # The finite expected local logarithmic pressure comparison -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def phaseLogPressureError (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ)
    (p : SampleSpace ι × ℂ) : ℝ :=
  |normalizedPhaseLog w a (randomMatrix S p.1) p.2 - permanentPressure S a p.2|

def localLogPressureError (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (E : Set ℂ) : ℝ :=
  ∫ x, (∫ z in E, phaseLogPressureError w S a (x, z)) ∂sampleMeasure L ι

theorem phaseLogPressureError_measurable (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) :
    Measurable (phaseLogPressureError w S a) :=
  ((normalizedPhaseLog_random_joint_measurable w a (randomMatrix_continuous S).measurable).sub
    ((permanentPressure_measurable S a).comp measurable_snd)).abs

theorem localLogPressureError_nonneg (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (E : Set ℂ) : 0 ≤ localLogPressureError L w S a E :=
  integral_nonneg (fun x => integral_nonneg (fun z => abs_nonneg _))

theorem phaseLogPressureError_fiber_integrable (L : EntryLaw) {n : ℕ}
    (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ) (z : ℂ) :
    Integrable (fun x => phaseLogPressureError w S a (x, z)) (sampleMeasure L.toCenteredUnitLaw (Fin n)) := by
  have hh := (((randomPolynomialValue_log_integrable L w S a z).div_const n).sub
    (integrable_const (permanentPressure S a z))).abs
  simpa only [phaseLogPressureError, normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin] using! hh

theorem finite_local_log_pressure_error_bound (L : CenteredUnitLaw) {B β R : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 0 < n → ∀ (w : PermutationPhases (Fin n))
      (S : Profile (Fin n)), (∀ i j, 0 ≤ S i j) → ∀ (a : Fin n → ℂ) (E : Set ℂ)
      [IsFiniteMeasure ((volume : Measure ℂ).restrict E)],
      IntegrableOn (phaseRelativeFourthMoment L w S a) E →
      (∀ᵐ z ∂((volume : Measure ℂ).restrict E), 0 ≤ phaseRelativeFourthMoment L w S a z) →
      Integrable (phaseLogPressureError w S a) ((sampleMeasure L (Fin n)).prod ((volume : Measure ℂ).restrict E)) ∧
      localLogPressureError L w S a E ≤ K *
        (Real.sqrt (((volume : Measure ℂ).restrict E).real Set.univ * localRelativeFourthIntegral L w S a E) +
          localRelativeFourthIntegral L w S a E + ((volume : Measure ℂ).restrict E).real Set.univ * Real.sqrt (1 / (n : ℝ))) := by
  obtain ⟨K, hK, hComp⟩ := phase_log_pressure_comparison L hB hβ hEntry hR
  refine ⟨K, hK, ?_⟩
  intro n hn w S hS a E _ hiR hpR
  let μ := sampleMeasure L (Fin n)
  let ν := (volume : Measure ℂ).restrict E
  let f := phaseRelativeFourthMoment L w S a
  let G := fun z => K * (Real.sqrt (f z) + f z + Real.sqrt (1 / (n : ℝ)))
  have hSqrt := integrable_sqrt_bound ν hiR hpR
  have hiG : Integrable G ν := ((hSqrt.1.add hiR).add (integrable_const _)).const_mul K
  have hFib : ∀ᵐ z ∂ν, Integrable (fun x => phaseLogPressureError w S a (x, z)) μ ∧
      (∫ x, phaseLogPressureError w S a (x, z) ∂μ) ≤ G z := by
    filter_upwards [ae_restrict_of_ae (hComp hn w S hS a)] with z hz
    refine ⟨phaseLogPressureError_fiber_integrable (L.withPowerSmallBall hB hβ hEntry) w S a z, ?_⟩
    simpa only [phaseLogPressureError, normalizedPhaseLog, randomPolynomialValue, Fintype.card_fin,
      G, f, phaseRelativeFourthMoment, phaseFourthMoment] using! hz
  have hJoint := integrable_nonnegative_prod_of_integrable_fiber_bound ν μ
    ((phaseLogPressureError_measurable w S a).comp measurable_swap)
    (fun p => abs_nonneg _) G hiG hFib
  have hiJoint : Integrable (phaseLogPressureError w S a) (μ.prod ν) := by
    simpa only [Function.comp_def] using! hJoint.1.swap
  refine ⟨hiJoint, ?_⟩
  have hSwap := integral_integral_swap (f := fun x z => phaseLogPressureError w S a (x, z)) hiJoint
  change (∫ x, (∫ z, phaseLogPressureError w S a (x, z) ∂ν) ∂μ) =
      ∫ z, (∫ x, phaseLogPressureError w S a (x, z) ∂μ) ∂ν at hSwap
  have hMean := integral_mono_ae hiJoint.integral_prod_right hiG (hFib.mono (fun z hz => hz.2))
  have hiF : Integrable f ν := hiR
  have hiSqrtF : Integrable (fun z => Real.sqrt (f z)) ν := hSqrt.1
  have hiSum : Integrable (fun z => Real.sqrt (f z) + f z) ν := hiSqrtF.add hiF
  have hGIntegral : (∫ z, G z ∂ν) = K *
      ((∫ z, Real.sqrt (f z) ∂ν) + (∫ z, f z ∂ν) + ν.real Set.univ * Real.sqrt (1 / (n : ℝ))) := by
    dsimp only [G]
    rw [integral_const_mul]
    rw [integral_add hiSum (integrable_const _), integral_add hiSqrtF hiF, integral_const]
    simp only [smul_eq_mul]
  change (∫ x, (∫ z, phaseLogPressureError w S a (x, z) ∂ν) ∂μ) ≤ _
  rw [hSwap]
  apply hMean.trans
  rw [hGIntegral]
  apply mul_le_mul_of_nonneg_left _ hK.le
  exact add_le_add (add_le_add hSqrt.2 (le_refl _)) (le_refl _)

end EllipticLaw.Section4
