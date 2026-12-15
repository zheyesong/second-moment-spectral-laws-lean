module

public import EllipticLaw.Appendix.ExpectedRegularizedHeight
public import EllipticLaw.Appendix.HeightPotentialConvergence
public import EllipticLaw.Appendix.PositiveLogDetPotential

/-! # The finite-to-Dyson potential bridge for varying random matrices -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_regularizedPotential_tendsto_of_heightTrace
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hFrob : ∀ n, Integrable (fun w => matrixFrobeniusSq (X n w)) (μ n))
    (C : ℝ) (hMoment : ∀ n, (∫ w, matrixFrobeniusSq (X n w) ∂μ n) ≤ 2*C*(n+1:ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ)
    (hTrace : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => expectedRegularizedHeightTrace (μ n) (X n) η) atTop
        (nhds (ellipticDysonV ρ z η)))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedPotential (μ n) (X n) η) atTop
      (nhds (ellipticDysonPotential ρ z η)) := by
  apply height_potential_convergence_of_trace_limit
    (F := fun n => expectedRegularizedPotential (μ n) (X n))
    (f := fun n => expectedRegularizedHeightTrace (μ n) (X n)) hρ hρ1 z
    (fun n t ht => hasDerivAt_expectedRegularizedPotential (μ n) (X n) (hX n) (hFrob n) ht)
    (fun n => expectedRegularizedHeightTrace_continuousOn (μ n) (X n) (hX n))
    (fun n t ht => expectedRegularizedHeightTrace_bounds (μ n) (X n) (hX n) ht) C _ hTrace hη
  intro n t ht
  have hh := expectedRegularizedPotential_height_error (μ n) (X n) (hX n) (hFrob n) ht
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hn : 0 < (n+1:ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right (hMoment n)
    (show 0 ≤ 2*(n+1:ℝ)*t^2 by positivity)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at *
  convert hdiv using 1
  field_simp
  <;> ring

theorem characteristicShift_frobeniusSq_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hFrob : Integrable (fun w => matrixFrobeniusSq (X w)) μ) (z : ℂ) :
    Integrable (fun w => matrixFrobeniusSq (Matrix.scalar ι z-X w)) μ := by
  have hdom := (integrable_const (2*Fintype.card ι*‖z‖^2)).add (hFrob.const_mul 2)
  apply hdom.mono_nonneg
  · have hm : Measurable (fun w => matrixFrobeniusSq (Matrix.scalar ι z-X w)) := by
      unfold matrixFrobeniusSq
      fun_prop
    exact hm.aestronglyMeasurable
  · exact ae_of_all _ (fun w => matrixFrobeniusSq_nonneg _)
  · exact ae_of_all _ (fun w => matrixFrobeniusSq_characteristic_shift_le (X w) z)

theorem characteristicShift_expected_frobeniusSq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix ι ι ℂ) (hX : Measurable X)
    (hFrob : Integrable (fun w => matrixFrobeniusSq (X w)) μ) (z : ℂ) :
    (∫ w, matrixFrobeniusSq (Matrix.scalar ι z-X w) ∂μ) ≤
      2*Fintype.card ι*‖z‖^2+2*(∫ w, matrixFrobeniusSq (X w) ∂μ) := by
  have hh := integral_mono (characteristicShift_frobeniusSq_integrable μ X hX hFrob z)
    ((integrable_const (2*Fintype.card ι*‖z‖^2)).add (hFrob.const_mul 2))
    (fun w => matrixFrobeniusSq_characteristic_shift_le (X w) z)
  dsimp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (hFrob.const_mul 2), integral_const,
    probReal_univ,one_smul,integral_const_mul] at hh
  exact hh

end EllipticLaw
