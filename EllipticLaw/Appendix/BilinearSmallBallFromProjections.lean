module

public import EllipticLaw.Appendix.MatrixProjectionNonzero
public import EllipticLaw.Appendix.ProductRealFiberMeasure
public import EllipticLaw.Appendix.SmallBallDomination

/-! # Bilinear concentration from projection small balls and matrix inverse moments -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasPowerSmallBall.mono_power {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C α β : ℝ} (h : HasPowerSmallBall μ f C α)
    (hC : 0 ≤ C) (hβα : β ≤ α) : HasPowerSmallBall μ f C β := by
  intro t ht ht1
  exact (h t ht ht1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht1.le hβα) hC))

theorem linear_form_probability_at_scale {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] {C b : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b)
    (hSB : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)) C b)
    (a : Fin d → ℂ) (ha : 0 < coefficientEnergy a) {s : ℝ} (hs : 0 < s) :
    μ.real {x | ‖coordinateLinearForm a (fun j => x j)‖ ≤ s} ≤
      C*s^b * coefficientEnergy a ^ (-b/2) := by
  let B := Real.sqrt (coefficientEnergy a)
  have hB : 0 < B := Real.sqrt_pos.mpr ha
  have hh := (hSB (normalizedLinearCoefficients a) (normalizedLinearCoefficients_energy a ha)).all_positive
    hC hb (s/B) (div_pos hs hB)
  have he : {x : Coordinates d | ‖coordinateLinearForm (normalizedLinearCoefficients a) (fun j => x j)‖ ≤ s/B} =
      {x | ‖coordinateLinearForm a (fun j => x j)‖ ≤ s} := by
    ext x
    change (‖coordinateLinearForm (normalizedLinearCoefficients a) (fun j => x j)‖ ≤ s/B) ↔
      (‖coordinateLinearForm a (fun j => x j)‖ ≤ s)
    rw [normalizedLinearCoefficients_form,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,
      div_le_div_iff_of_pos_right hB]
  rw [he] at hh
  have hp : μ.real {x | ‖coordinateLinearForm a (fun j => x j)‖ ≤ s} ≤ C*(s/B)^b := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [← measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(s/B)^b)] using h
  have hpow : (s/B)^b = s^b * coefficientEnergy a ^ (-b/2) := by
    rw [Real.div_rpow hs.le hB.le,div_eq_mul_inv,← Real.rpow_neg hB.le]
    dsimp only [B]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ha.le]
    congr 2
    ring
  rw [hpow] at hp
  nlinarith

theorem coordinateBilinearForm_as_linear {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y : Coordinates e) :
    coordinateBilinearForm K x y =
      coordinateLinearForm (fun i => coordinateLinearForm (K i) (fun j => y j)) (fun i => x i) := by
  simp only [coordinateBilinearForm,coordinateLinearForm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilinear_probability_from_projection_negativeMoment {d e : ℕ}
    (μ : Measure (Coordinates d)) (ν : Measure (Coordinates e))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C b : ℝ} (hC : 1 ≤ C) (hb : 0 ≤ b)
    (hSB : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)) C b)
    (K : Fin d → Fin e → ℂ)
    (hpos : ∀ᵐ y ∂ν, 0 < matrixCoordinateSquareSum K y)
    (hNeg : Integrable (fun y => matrixCoordinateSquareSum K y ^ (-b/2)) ν)
    {s : ℝ} (hs : 0 < s) :
    (μ.prod ν).real {p | ‖coordinateBilinearForm K p.1 p.2‖ ≤ s} ≤
      C*s^b * (∫ y, matrixCoordinateSquareSum K y ^ (-b/2) ∂ν) := by
  let S : Set (Coordinates d × Coordinates e) := {p | ‖coordinateBilinearForm K p.1 p.2‖ ≤ s}
  have hS : MeasurableSet S := by unfold S coordinateBilinearForm; measurability
  have hg : Integrable (fun y => C*s^b * matrixCoordinateSquareSum K y ^ (-b/2)) ν := hNeg.const_mul _
  have hf : ∀ᵐ y ∂ν, μ.real {x | (x,y) ∈ S} ≤ C*s^b * matrixCoordinateSquareSum K y ^ (-b/2) := by
    filter_upwards [hpos] with y hy
    let a : Fin d → ℂ := fun i => coordinateLinearForm (K i) (fun j => y j)
    have he : coefficientEnergy a = matrixCoordinateSquareSum K y := rfl
    have hp := linear_form_probability_at_scale μ hC hb hSB a (by rw [he]; exact hy) hs
    rw [he] at hp
    simpa only [S,Set.mem_ofPred_eq,coordinateBilinearForm_as_linear,a] using! hp
  have hh := product_real_fiber_bound μ ν hS hg hf
  rw [integral_const_mul] at hh
  exact hh

end EllipticLaw
