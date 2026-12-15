module

public import EllipticLaw.Appendix.StarIntegrability

/-! # Appendix A.3: centering of every nonconstant star component -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateBilinearForm_mean_zero (P Q : PairLaw) (K : Fin P.dim → Fin Q.dim → ℂ) :
    (∫ ω : Coordinates P.dim × Coordinates Q.dim,
      coordinateBilinearForm K ω.1 ω.2 ∂P.law.prod Q.law) = 0 := by
  have hi (i : Fin P.dim) (k : Fin Q.dim) :
      Integrable (fun ω : Coordinates P.dim × Coordinates Q.dim =>
        K i k * (ω.1 i : ℂ) * (ω.2 k : ℂ)) (P.law.prod Q.law) := by
    have h := (memLp_two_independent_mul ((P.memLp_realCoordinate i).ofReal (K := ℂ))
      ((Q.memLp_realCoordinate k).ofReal (K := ℂ))).const_mul (K i k)
    simpa only [mul_assoc] using! h.integrable (by norm_num)
  unfold coordinateBilinearForm
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun k _ => hi i k)]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_prod_mul (fun x : Coordinates P.dim => (x i : ℂ))
    (fun y : Coordinates Q.dim => (y k : ℂ)), integral_complex_ofReal,
    integral_complex_ofReal, P.centered_realCoordinate, Q.centered_realCoordinate]
  simp

theorem crossLocalFunction_mean_zero (P Q : PairLaw) (a : CrossCoefficients P Q) :
    (∫ ω, crossLocalFunction P Q a ω ∂P.law.prod Q.law) = 0 :=
  coordinateBilinearForm_mean_zero P Q (fun i k => a (i, k))

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem starComponent_mean (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) :
    (∫ ω, starComponent P D c g ω ∂starMeasure P D ι) = if g = .constant then c .constant else 0 := by
  cases g with
  | constant => simp [starComponent_constant]
  | diagonal =>
    simp only [reduceCtorEq, ite_false]
    simp_rw [starComponent_diagonal]
    rw [integral_comp_measurePreserving (starMeasure_diagonal_map P D ι)
      ((diagonalLocalFunction_memLp D _).integrable (by norm_num)).aestronglyMeasurable]
    exact D.linear_mean_zero (coordinateFormLinearMap (fun i => c (.diagonal i)))
  | pair j =>
    simp only [reduceCtorEq, ite_false]
    simp_rw [starComponent_pair]
    rw [integral_comp_measurePreserving (starMeasure_pair_map P D ι j)
      ((pairLocalFunction_memLp P _).integrable (by norm_num)).aestronglyMeasurable]
    exact pairSingleBlock_mean_zero P (coordinateFormLinearMap (fun i => c (.linear j i))) (c (.within j))
  | cross e =>
    simp only [reduceCtorEq, ite_false]
    simp_rw [starComponent_cross]
    rw [integral_comp_measurePreserving (starMeasure_cross_map P D ι e.1.1 e.1.2 (ne_of_lt e.2))
      ((crossLocalFunction_memLp P P _).integrable (by norm_num)).aestronglyMeasurable]
    exact crossLocalFunction_mean_zero P P _

theorem starPolynomial_mean (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ ω, starPolynomialEval P D c ω ∂starMeasure P D ι) = c .constant := by
  have he := funext (starPolynomialEval_eq_components P D c)
  rw [he, integral_finsetSum _ (fun g _ => (starComponent_memLp P D c g).integrable (by norm_num))]
  simp_rw [starComponent_mean]
  simp

end EllipticLaw
