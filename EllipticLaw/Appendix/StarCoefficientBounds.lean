module

public import EllipticLaw.Appendix.StarSecondMomentIdentity

/-! # Appendix A.3: star coefficient energy and the actual second moment, uniformly in star size -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

universe u

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starComponentEnergy (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) : ℝ :=
  match g with
  | .constant => ‖c .constant‖ ^ 2
  | .diagonal => coefficientEnergy (fun i => c (.diagonal i))
  | .pair j => localCoefficientEnergy (starPairCoefficients P D c j)
  | .cross e => coefficientEnergy (starCrossCoefficients P D c e)

theorem starComponentEnergy_nonneg (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (g : StarComponentIndex ι) : 0 ≤ starComponentEnergy P D c g := by
  cases g with
  | constant => exact sq_nonneg _
  | diagonal => exact coefficientEnergy_nonneg _
  | pair j => exact localCoefficientEnergy_nonneg _
  | cross e => exact coefficientEnergy_nonneg _

theorem starFeatureEnergy_eq_componentSum (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    coefficientEnergy c = ∑ g, starComponentEnergy P D c g := by
  unfold coefficientEnergy
  rw [sum_starFeatureIndex, sum_starComponentIndex]
  simp only [starComponentEnergy, coefficientEnergy, localCoefficientEnergy,
    starPairCoefficients, starCrossCoefficients, Fintype.sum_prod_type, Finset.sum_add_distrib]
  abel

omit [Fintype ι] [LinearOrder ι] in
/-- Constants depend on the two fixed laws, and are chosen before the finite star index type. -/
theorem starPolynomial_secondMoment_coefficient_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ),
      coefficientEnergy c ≤ C * (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) ≤ C * coefficientEnergy c := by
  obtain ⟨Cp, hCp, hp⟩ := P.localCoefficient_secondMoment_bounds
  obtain ⟨Cd, hCd, hd⟩ := D.coefficient_secondMoment_bounds
  obtain ⟨Cx, hCx, hx⟩ := P.crossCoefficient_secondMoment_bounds P
  let C := Cp + Cd + Cx + 1
  have hC : 0 < C := by dsimp [C]; linarith
  have hCpC : Cp ≤ C := by dsimp [C]; linarith
  have hCdC : Cd ≤ C := by dsimp [C]; linarith
  have hCxC : Cx ≤ C := by dsimp [C]; linarith
  have hOneC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, fun ι _ _ c => ?_⟩
  have hg : ∀ g : StarComponentIndex ι,
      starComponentEnergy P D c g ≤ C * starLocalSecondMoment P D c g ∧
      starLocalSecondMoment P D c g ≤ C * starComponentEnergy P D c g := by
    intro g
    have he := starComponentEnergy_nonneg P D c g
    have hm := starLocalSecondMoment_nonneg P D c g
    cases g with
    | constant =>
      dsimp only [starComponentEnergy, starLocalSecondMoment] at he hm ⊢
      constructor <;> nlinarith
    | diagonal =>
      dsimp only [starComponentEnergy, starLocalSecondMoment] at he hm ⊢
      exact ⟨(hd _).1.trans (mul_le_mul_of_nonneg_right hCdC hm),
        (hd _).2.trans (mul_le_mul_of_nonneg_right hCdC he)⟩
    | pair j =>
      dsimp only [starComponentEnergy, starLocalSecondMoment] at he hm ⊢
      exact ⟨(hp _).1.trans (mul_le_mul_of_nonneg_right hCpC hm),
        (hp _).2.trans (mul_le_mul_of_nonneg_right hCpC he)⟩
    | cross e =>
      dsimp only [starComponentEnergy, starLocalSecondMoment] at he hm ⊢
      exact ⟨(hx _).1.trans (mul_le_mul_of_nonneg_right hCxC hm),
        (hx _).2.trans (mul_le_mul_of_nonneg_right hCxC he)⟩
  rw [starPolynomial_secondMoment_eq_localSum, starFeatureEnergy_eq_componentSum P D c]
  constructor
  · calc
      (∑ g, starComponentEnergy P D c g) ≤ ∑ g, C * starLocalSecondMoment P D c g :=
        Finset.sum_le_sum (fun g _ => (hg g).1)
      _ = _ := (Finset.mul_sum _ _ _).symm
  · calc
      (∑ g, starLocalSecondMoment P D c g) ≤ ∑ g, C * starComponentEnergy P D c g :=
        Finset.sum_le_sum (fun g _ => (hg g).2)
      _ = _ := (Finset.mul_sum _ _ _).symm

end EllipticLaw
