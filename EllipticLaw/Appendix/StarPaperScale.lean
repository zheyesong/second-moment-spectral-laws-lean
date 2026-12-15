module

public import EllipticLaw.Appendix.PairProductMatrix

/-! # Appendix A.3: the precise Frobenius-weighted coefficient scales in (A.3) -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

universe u

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starFeatureWeight (f : StarFeatureIndex ι P.dim D.dim) : ℝ :=
  match f with
  | .within _ => P.productMatrixEnergy
  | _ => 1

/-- The square of the paper's `M` scale, with the within-pair Frobenius weight. -/
def starPaperMSq (c : StarFeatureIndex ι P.dim D.dim → ℂ) : ℝ :=
  ∑ f, starFeatureWeight P D f * ‖c f‖ ^ 2

/-- The nonconstant part of the same coefficient scale. -/
def starPaperBSq (c : StarFeatureIndex ι P.dim D.dim → ℂ) : ℝ :=
  coefficientEnergy (fun i => c (.diagonal i)) +
    (∑ j, ((∑ i, ‖c (.linear j i)‖ ^ 2) +
      ∑ i, ∑ k, ‖c (.within j) * P.productMatrix i k‖ ^ 2)) +
    ∑ e, coefficientEnergy (starCrossCoefficients P D c e)

theorem starFeatureWeight_pos (f : StarFeatureIndex ι P.dim D.dim) : 0 < starFeatureWeight P D f := by
  cases f <;> first | exact P.productMatrixEnergy_pos | exact zero_lt_one

theorem starPaperMSq_nonneg (c : StarFeatureIndex ι P.dim D.dim → ℂ) : 0 ≤ starPaperMSq P D c :=
  Finset.sum_nonneg (fun f _ => mul_nonneg (starFeatureWeight_pos P D f).le (sq_nonneg _))

theorem starPaperBSq_nonneg (c : StarFeatureIndex ι P.dim D.dim → ℂ) : 0 ≤ starPaperBSq P D c := by
  unfold starPaperBSq
  exact add_nonneg (add_nonneg (coefficientEnergy_nonneg _)
    (Finset.sum_nonneg (fun _ _ => add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))))
    (Finset.sum_nonneg (fun _ _ => coefficientEnergy_nonneg _))

theorem starPaperMSq_eq_constant_add_BSq (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperMSq P D c = ‖c .constant‖ ^ 2 + starPaperBSq P D c := by
  unfold starPaperMSq
  rw [sum_starFeatureIndex]
  simp only [starFeatureWeight, one_mul, starPaperBSq, coefficientEnergy,
    starCrossCoefficients, Fintype.sum_prod_type, Finset.sum_add_distrib,
    P.scaled_productMatrixEnergy, mul_comm P.productMatrixEnergy]
  abel

theorem starPaperMSq_energy_bounds (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    min 1 P.productMatrixEnergy * coefficientEnergy c ≤ starPaperMSq P D c ∧
    starPaperMSq P D c ≤ max 1 P.productMatrixEnergy * coefficientEnergy c := by
  have hw (f : StarFeatureIndex ι P.dim D.dim) :
      min 1 P.productMatrixEnergy ≤ starFeatureWeight P D f ∧
      starFeatureWeight P D f ≤ max 1 P.productMatrixEnergy := by
    cases f <;> simp only [starFeatureWeight]
    all_goals first
      | exact ⟨min_le_left _ _, le_max_left _ _⟩
      | exact ⟨min_le_right _ _, le_max_right _ _⟩
  constructor
  · unfold coefficientEnergy starPaperMSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right (hw f).1 (sq_nonneg _))
  · unfold coefficientEnergy starPaperMSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right (hw f).2 (sq_nonneg _))

omit [Fintype ι] [LinearOrder ι] in
/-- The second-moment comparison in Lemma A.2 for fixed pair and diagonal laws,
with the exact coefficient scale (A.3), uniformly in the number of pair blocks. -/
theorem starPolynomial_paper_secondMoment_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ),
      starPaperMSq P D c ≤ C * (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) ≤ C * starPaperMSq P D c := by
  obtain ⟨A, hA, hb⟩ := starPolynomial_secondMoment_coefficient_bounds.{u} P D
  let lo := min 1 P.productMatrixEnergy
  let hi := max 1 P.productMatrixEnergy
  have hlo : 0 < lo := lt_min zero_lt_one P.productMatrixEnergy_pos
  have hhi : 0 ≤ hi := (le_max_left _ _).trans' zero_le_one
  let C := hi * A + A / lo + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hfirst : hi * A ≤ C := by dsimp [C]; linarith [div_pos hA hlo]
  have hsecond : A / lo ≤ C := by dsimp [C]; nlinarith [mul_nonneg hhi hA.le]
  refine ⟨C, hC, fun ι _ _ c => ?_⟩
  have hm : 0 ≤ ∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he := starPaperMSq_energy_bounds P D c
  constructor
  · calc
      starPaperMSq P D c ≤ hi * coefficientEnergy c := he.2
      _ ≤ hi * (A * (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι)) :=
        mul_le_mul_of_nonneg_left (hb ι c).1 hhi
      _ ≤ C * (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) := by nlinarith
  · have hcoeff : coefficientEnergy c ≤ starPaperMSq P D c / lo :=
      (le_div_iff₀ hlo).mpr (by simpa only [mul_comm] using he.1)
    calc
      (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) ≤ A * coefficientEnergy c := (hb ι c).2
      _ ≤ A * (starPaperMSq P D c / lo) := mul_le_mul_of_nonneg_left hcoeff hA.le
      _ ≤ C * starPaperMSq P D c := by
        have h := mul_le_mul_of_nonneg_right hsecond (starPaperMSq_nonneg P D c)
        simpa only [div_mul_eq_mul_div, mul_div_assoc] using h

end EllipticLaw
