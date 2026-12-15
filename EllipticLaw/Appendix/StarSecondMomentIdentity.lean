module

public import EllipticLaw.Appendix.StarComponentFormulas
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Appendix A.3: the actual star second moment is a sum of local second moments -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starComponentIndexEquiv : StarComponentIndex ι ≃ Unit ⊕ (Unit ⊕ (ι ⊕ OrderedEdge ι)) where
  toFun g := match g with
    | .constant => .inl ()
    | .diagonal => .inr (.inl ())
    | .pair j => .inr (.inr (.inl j))
    | .cross e => .inr (.inr (.inr e))
  invFun g := match g with
    | .inl _ => .constant
    | .inr (.inl _) => .diagonal
    | .inr (.inr (.inl j)) => .pair j
    | .inr (.inr (.inr e)) => .cross e
  left_inv g := by cases g <;> rfl
  right_inv g := by
    rcases g with u | v | j | e
    · cases u; rfl
    · cases v; rfl
    · rfl
    · rfl

theorem sum_starComponentIndex {R : Type*} [AddCommMonoid R] (F : StarComponentIndex ι → R) :
    (∑ g, F g) = F .constant + (F .diagonal + ((∑ j, F (.pair j)) + ∑ e, F (.cross e))) := by
  rw [← (starComponentIndexEquiv (ι := ι)).symm.sum_comp F]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

variable (P : PairLaw) (D : DiagonalLaw)

def starLocalSecondMoment (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) : ℝ :=
  match g with
  | .constant => ‖c .constant‖ ^ 2
  | .diagonal => ∫ x, ‖diagonalLocalFunction D (fun i => c (.diagonal i)) x‖ ^ 2 ∂D.law
  | .pair j => ∫ x, ‖pairLocalFunction P (starPairCoefficients P D c j) x‖ ^ 2 ∂P.law
  | .cross e => ∫ ω, ‖crossLocalFunction P P (starCrossCoefficients P D c e) ω‖ ^ 2 ∂P.law.prod P.law

theorem starLocalSecondMoment_nonneg (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (g : StarComponentIndex ι) : 0 ≤ starLocalSecondMoment P D c g := by
  cases g <;> first | exact sq_nonneg _ | exact integral_nonneg (fun _ => sq_nonneg _)

theorem starComponent_secondMoment (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) :
    (∫ ω, ‖starComponent P D c g ω‖ ^ 2 ∂starMeasure P D ι) = starLocalSecondMoment P D c g := by
  cases g with
  | constant => simp [starComponent_constant, starLocalSecondMoment]
  | diagonal =>
    simp_rw [starComponent_diagonal]
    exact integral_comp_measurePreserving (starMeasure_diagonal_map P D ι)
      (memLp_norm_square_integrable (diagonalLocalFunction_memLp D _)).aestronglyMeasurable
  | pair j =>
    simp_rw [starComponent_pair]
    exact integral_comp_measurePreserving (starMeasure_pair_map P D ι j)
      (memLp_norm_square_integrable (pairLocalFunction_memLp P _)).aestronglyMeasurable
  | cross e =>
    simp_rw [starComponent_cross]
    exact integral_comp_measurePreserving (starMeasure_cross_map P D ι e.1.1 e.1.2 (ne_of_lt e.2))
      (memLp_norm_square_integrable (crossLocalFunction_memLp P P _)).aestronglyMeasurable

theorem starPolynomial_secondMoment_eq_localSum (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) =
      ∑ g, starLocalSecondMoment P D c g := by
  rw [starPolynomial_secondMoment_by_components]
  apply Finset.sum_congr rfl
  intro g _
  exact starComponent_secondMoment P D c g

end EllipticLaw
