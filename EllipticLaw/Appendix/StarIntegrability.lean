module

public import EllipticLaw.Appendix.StarSecondMomentIdentity

/-! # Appendix A.3: actual square integrability of every star component and polynomial -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem starComponent_memLp (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι) :
    MemLp (starComponent P D c g) 2 (starMeasure P D ι) := by
  cases g with
  | constant =>
    have he := funext (starComponent_constant P D c)
    rw [he]
    exact memLp_const _
  | diagonal =>
    have he := funext (starComponent_diagonal P D c)
    rw [he]
    exact (diagonalLocalFunction_memLp D _).comp_measurePreserving (starMeasure_diagonal_map P D ι)
  | pair j =>
    have he := funext (starComponent_pair P D c j)
    rw [he]
    exact (pairLocalFunction_memLp P _).comp_measurePreserving (starMeasure_pair_map P D ι j)
  | cross e =>
    have he := funext (starComponent_cross P D c e)
    rw [he]
    exact (crossLocalFunction_memLp P P _).comp_measurePreserving
      (starMeasure_cross_map P D ι e.1.1 e.1.2 (ne_of_lt e.2))

theorem starPolynomial_memLp (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    MemLp (starPolynomialEval P D c) 2 (starMeasure P D ι) := by
  have he := funext (starPolynomialEval_eq_components P D c)
  rw [he]
  exact memLp_finsetSum _ (fun g _ => starComponent_memLp P D c g)

end EllipticLaw
