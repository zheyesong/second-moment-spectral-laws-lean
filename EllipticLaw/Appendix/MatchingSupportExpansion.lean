module

public import EllipticLaw.Appendix.ActiveCyclePolynomial

/-!
# Appendix A.1: a positive matching-complement expansion

The actual second moment is a positive sum of squared complementary matching
polynomials. The coefficients are the squared norms of the active cycle
polynomials. Identifying these coefficients with the explicit cycle weights
is a separate finite combinatorial step.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}

theorem activeCyclePolynomial_square_integrable (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (B : Finset (MatrixBlockIndex n)) :
    Integrable (fun x => ‖activeCyclePolynomial P D S B x‖ ^ 2)
      (Measure.pi (matrixBlockMeasure P D n)) := by
  unfold activeCyclePolynomial
  apply finite_sum_norm_sq_integrable
  intro ρ τ
  exact activeBlockTensor_gram_integrable (matrixBlockMeasure P D n) _ _ B
    (matrixBlockFactor_memLp P D S 0 _)
    (matrixBlockFactor_memLp P D S 0 _)

def activeSupportWeight (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) : ℝ :=
  ∫ x, ‖activeCyclePolynomial P D S B x‖ ^ 2 ∂Measure.pi (matrixBlockMeasure P D n)

theorem activeSupportWeight_nonneg (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) : 0 ≤ activeSupportWeight P D S B :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem matrixSupportComponent_secondMoment (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    (B : Finset (MatrixBlockIndex n)) :
    (∫ x, ‖matrixSupportComponent P D S z B x‖ ^ 2
      ∂Measure.pi (matrixBlockMeasure P D n)) =
      ‖(matchingPolynomial S P.tau (supportVertices B)ᶜ).eval z‖ ^ 2 *
        activeSupportWeight P D S B := by
  simp_rw [matrixSupportComponent_eq_active_mul_matching P D S hS, norm_mul, mul_pow]
  rw [integral_mul_const]
  exact mul_comm _ _

theorem secondMoment_eq_matching_support_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      ∑ B : Finset (MatrixBlockIndex n),
        ‖(matchingPolynomial S P.tau (supportVertices B)ᶜ).eval z‖ ^ 2 *
          activeSupportWeight P D S B := by
  rw [secondMoment_eq_active_support_sum P D S hsym]
  apply Finset.sum_congr rfl
  intro B _
  exact matrixSupportComponent_secondMoment P D S hS z B

def activeVertexWeight (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (I : Finset (Fin n)) : ℝ :=
  ∑ B ∈ Finset.univ.filter (fun B : Finset (MatrixBlockIndex n) => supportVertices B = I),
    activeSupportWeight P D S B

theorem activeVertexWeight_nonneg (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (I : Finset (Fin n)) : 0 ≤ activeVertexWeight P D S I :=
  Finset.sum_nonneg (fun B _ => activeSupportWeight_nonneg P D S B)

/-- The subset/matching-polynomial part of (A.1), for the actual reciprocal
matrix law and every dimension. The active coefficient is defined by a genuine
finite sum of squared norms, and is nonnegative. -/
theorem secondMoment_eq_matching_vertex_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      ∑ I : Finset (Fin n), ‖(matchingPolynomial S P.tau Iᶜ).eval z‖ ^ 2 *
        activeVertexWeight P D S I := by
  classical
  rw [secondMoment_eq_matching_support_sum P D S hS hsym]
  rw [← Finset.sum_fiberwise Finset.univ supportVertices]
  apply Finset.sum_congr rfl
  intro I _
  unfold activeVertexWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [(Finset.mem_filter.mp hB).2]

end EllipticLaw
