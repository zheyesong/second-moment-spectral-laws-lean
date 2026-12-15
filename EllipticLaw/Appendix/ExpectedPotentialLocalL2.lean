module

public import EllipticLaw.Appendix.RandomPotentialLocalL2
public import EllipticLaw.Appendix.MeanSquareProductBound
public import EllipticLaw.Appendix.IntegralSquareConvergence

/-! # Dimension-uniform local square bounds for expected logarithmic potentials -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]

theorem expected_normalizedLogDet_local_square_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hF : Integrable (fun ω => matrixFrobeniusSq (X ω)) μ)
    (s : Set ℂ) (hs : volume s ≠ ∞)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (fun z => (∫ ω, normalizedLogDet (X ω) z ∂μ) ^ 2) s ∧
      (∫ z in s, (∫ ω, normalizedLogDet (X ω) z ∂μ) ^ 2) ≤
        2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) +
          volume.real s * (2 * (∫ ω, matrixFrobeniusSq (X ω) ∂μ) / Fintype.card ι) := by
  have hh := random_normalizedLogDet_local_square_bound μ X hX hF s hs hz2
  have hm := integrable_mean_square_le_product_square μ (volume.restrict s)
    (fun p : Ω × ℂ => normalizedLogDet (X p.1) p.2)
    (normalizedLogDet_random_joint_measurable hX) hh.1
  exact ⟨hm.1, hm.2.trans hh.2⟩

theorem reciprocalMatrix_expected_potential_local_square_bound (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s) :
    IntegrableOn (fun z => (∫ x, normalizedLogDet (reciprocalMatrix P D S x) z
      ∂sampleMeasure P D n) ^ 2) s ∧
      (∫ z in s, (∫ x, normalizedLogDet (reciprocalMatrix P D S x) z ∂sampleMeasure P D n) ^ 2) ≤
        2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) + 2 * volume.real s := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hh := expected_normalizedLogDet_local_square_bound (sampleMeasure P D n)
    (reciprocalMatrix P D S) (reciprocalMatrix_continuous P D S).measurable
    (reciprocalMatrix_frobeniusSq_integrable P D S hS.nonneg) s hs hz2
  rw [reciprocalMatrix_expected_frobeniusSq P D S hS, Fintype.card_fin] at hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [mul_div_cancel_right₀ 2 hn', mul_comm (volume.real s) 2] using! hh

theorem reciprocalMatrix_mean_local_L1_tendsto (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (U : ℂ → ℝ) (hU : Measurable U)
    (hmean : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun n => ∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z
        ∂sampleMeasure P D (n + 1)) atTop (nhds (U z))) :
    Tendsto (fun n => ∫ z in s,
      |(∫ x, normalizedLogDet (reciprocalMatrix P D (S.S n) x) z ∂sampleMeasure P D (n + 1)) - U z|)
      atTop (nhds 0) := by
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  apply tendsto_L1_of_integral_square_bound (volume.restrict s) _ U
    (fun n => (normalizedLogDet_canonical_mean_measurable P D (S.S n)).aestronglyMeasurable)
    hU.aestronglyMeasurable (2 * Real.pi + 2 * (∫ z in s, ‖z‖ ^ 2) + 2 * volume.real s)
  · intro n
    exact (reciprocalMatrix_expected_potential_local_square_bound P D (by omega) (S.S n)
      (S.stochastic n) s hs hz2).1
  · intro n
    exact (reciprocalMatrix_expected_potential_local_square_bound P D (by omega) (S.S n)
      (S.stochastic n) s hs hz2).2
  · exact hmean

end EllipticLaw
