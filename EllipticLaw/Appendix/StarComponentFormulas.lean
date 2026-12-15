module

public import EllipticLaw.Appendix.StarComponentMoments

/-! # Appendix A.3: explicit local formulas for every orthogonal star component -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starPairCoefficients (c : StarFeatureIndex ι P.dim D.dim → ℂ) (j : ι) : PairLocalCoefficients P :=
  (fun i => c (.linear j i), c (.within j))

def starCrossCoefficients (c : StarFeatureIndex ι P.dim D.dim → ℂ) (e : OrderedEdge ι) :
    CrossCoefficients P P := fun ik => c (.cross e ik.1 ik.2)

theorem starComponent_constant (c : StarFeatureIndex ι P.dim D.dim → ℂ) (ω : StarCoordinates P D ι) :
    starComponent P D c .constant ω = c .constant := by
  unfold starComponent groupedFeatureSum
  rw [sum_starFeatureIndex]
  simp [starFeatureComponent, starFeatureValue]

theorem starComponent_diagonal (c : StarFeatureIndex ι P.dim D.dim → ℂ) (ω : StarCoordinates P D ι) :
    starComponent P D c .diagonal ω = diagonalLocalFunction D (fun i => c (.diagonal i)) ω.1 := by
  unfold starComponent groupedFeatureSum
  rw [sum_starFeatureIndex]
  simp [starFeatureComponent, starFeatureValue, diagonalLocalFunction, coordinateLinearForm]

theorem starComponent_pair (c : StarFeatureIndex ι P.dim D.dim → ℂ) (j : ι)
    (ω : StarCoordinates P D ι) :
    starComponent P D c (.pair j) ω = pairLocalFunction P (starPairCoefficients P D c j) (ω.2 j) := by
  unfold starComponent groupedFeatureSum
  rw [sum_starFeatureIndex]
  simp [starFeatureComponent, starFeatureValue, pairLocalFunction, starPairCoefficients,
    coordinateLinearForm]

theorem starComponent_cross (c : StarFeatureIndex ι P.dim D.dim → ℂ) (e : OrderedEdge ι)
    (ω : StarCoordinates P D ι) :
    starComponent P D c (.cross e) ω =
      crossLocalFunction P P (starCrossCoefficients P D c e) (ω.2 e.1.1, ω.2 e.1.2) := by
  unfold starComponent groupedFeatureSum
  rw [sum_starFeatureIndex]
  simp [starFeatureComponent, starFeatureValue, crossLocalFunction, starCrossCoefficients,
    coordinateBilinearForm, mul_assoc]

theorem starPolynomialEval_explicit (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (ω : StarCoordinates P D ι) :
    starPolynomialEval P D c ω = c .constant +
      diagonalLocalFunction D (fun i => c (.diagonal i)) ω.1 +
      (∑ j, pairLocalFunction P (starPairCoefficients P D c j) (ω.2 j)) +
      ∑ e, crossLocalFunction P P (starCrossCoefficients P D c e) (ω.2 e.1.1, ω.2 e.1.2) := by
  unfold starPolynomialEval
  rw [sum_starFeatureIndex]
  simp only [starFeatureValue, mul_one, diagonalLocalFunction, coordinateLinearForm,
    pairLocalFunction, starPairCoefficients, crossLocalFunction, starCrossCoefficients,
    coordinateBilinearForm, Finset.sum_add_distrib]
  simp only [mul_assoc]
  abel

end EllipticLaw
