module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The actual spectral probability measure of a self-adjoint operator and a state

The measure is constructed from the real continuous functional calculus by
Riesz--Markov--Kakutani. Its integral identity is proved, not made a model field.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexOrder CompactlySupported

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def realPartContinuousState (φ : A →P[ℂ] ℂ) : A →L[ℝ] ℝ :=
  Complex.reCLM.comp (φ.toContinuousLinearMap.restrictScalars ℝ)

theorem realPartContinuousState_apply (φ : A →P[ℂ] ℂ) (x : A) :
    realPartContinuousState φ x = (φ x).re := rfl

def cfcRealStateFunctional (φ : A →P[ℂ] ℂ) {X : A} (hX : IsSelfAdjoint X) :
    C_c(spectrum ℝ X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := realPartContinuousState φ (cfcHom hX f.toContinuousMap)
  map_add' f g := by
    change realPartContinuousState φ (cfcHom hX (f.toContinuousMap + g.toContinuousMap)) = _
    rw [map_add, map_add]
  map_smul' c f := by
    change realPartContinuousState φ (cfcHom hX (c • f.toContinuousMap)) = _
    rw [map_smul, map_smul]
    rfl
  monotone' f g hfg := by
    have hC : cfcHom hX f.toContinuousMap ≤ cfcHom hX g.toContinuousMap :=
      (cfcHom_le_iff hX).mpr hfg
    exact (Complex.le_def.mp (φ.mono hC)).1

def cfcStateSpectralMeasure (φ : A →P[ℂ] ℂ) {X : A} (hX : IsSelfAdjoint X) :
    Measure (spectrum ℝ X) := RealRMK.rieszMeasure (cfcRealStateFunctional φ hX)

instance cfcStateSpectralMeasure_finite (φ : A →P[ℂ] ℂ) {X : A} (hX : IsSelfAdjoint X) :
    IsFiniteMeasure (cfcStateSpectralMeasure φ hX) := by
  unfold cfcStateSpectralMeasure
  infer_instance

theorem cfcStateSpectralMeasure_integral_continuous (φ : A →P[ℂ] ℂ) {X : A}
    (hX : IsSelfAdjoint X) (f : C(spectrum ℝ X, ℝ)) :
    (∫ t, f t ∂cfcStateSpectralMeasure φ hX) = (φ (cfcHom hX f)).re := by
  let f' : C_c(spectrum ℝ X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure (cfcRealStateFunctional φ hX) f'

theorem cfcStateSpectralMeasure_mass (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) {X : A}
    (hX : IsSelfAdjoint X) : (cfcStateSpectralMeasure φ hX).real Set.univ = 1 := by
  have h := cfcStateSpectralMeasure_integral_continuous φ hX (1 : C(spectrum ℝ X, ℝ))
  rw [map_one, hOne] at h
  simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, Complex.one_re] using h

theorem cfcStateSpectralMeasure_probability (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) {X : A}
    (hX : IsSelfAdjoint X) : IsProbabilityMeasure (cfcStateSpectralMeasure φ hX) := by
  constructor
  have h := cfcStateSpectralMeasure_mass φ hOne hX
  rw [← ENNReal.ofReal_toReal (measure_ne_top (cfcStateSpectralMeasure φ hX) Set.univ)]
  change ENNReal.ofReal ((cfcStateSpectralMeasure φ hX).real Set.univ) = 1
  rw [h]
  simp

theorem cfcStateSpectralMeasure_integral (φ : A →P[ℂ] ℂ) {X : A} (hX : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ X)) :
    (φ (cfc f X)).re = ∫ t, f (t : ℝ) ∂cfcStateSpectralMeasure φ hX := by
  rw [cfc_apply f X hX hf]
  exact (cfcStateSpectralMeasure_integral_continuous φ hX
    ⟨fun t => f (t : ℝ), hf.restrict⟩).symm

end EllipticLaw.Section4
