module

public import EllipticLaw.Appendix.CoupledStarMeanSquare
public import EllipticLaw.Appendix.TensorLp

/-! # Appendix A.4: measurability and L2 of both coupled evaluations -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem starFeatureValue_continuous (f : StarFeatureIndex ι P.dim D.dim) :
    Continuous (starFeatureValue P D f) := by
  have hU := P.U.continuous_of_finiteDimensional
  have hV := P.V.continuous_of_finiteDimensional
  cases f <;> unfold starFeatureValue <;> fun_prop

theorem starPolynomialEval_continuous (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    Continuous (starPolynomialEval P D c) := by
  have hf := starFeatureValue_continuous P D (ι := ι)
  unfold starPolynomialEval
  fun_prop

theorem coupledStarLeft_polynomial_measurable (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    Measurable (fun x => starPolynomialEval P D c (coupledStarLeft x)) :=
  (starPolynomialEval_continuous P D c).measurable.comp (coupledStarLeft_measurePreserving C ι).measurable

theorem coupledStarRight_polynomial_measurable (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    Measurable (fun x => starPolynomialEval P D c (coupledStarRight x)) :=
  (starPolynomialEval_continuous P D c).measurable.comp (coupledStarRight_measurePreserving C ι).measurable

theorem coupledStarLeft_polynomial_memLp (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    MemLp (fun x => starPolynomialEval P D c (coupledStarLeft x)) 2 (coupledStarMeasure C ι) :=
  (starPolynomial_memLp P D c).comp_measurePreserving (coupledStarLeft_measurePreserving C ι)

theorem coupledStarRight_polynomial_memLp (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    MemLp (fun x => starPolynomialEval P D c (coupledStarRight x)) 2 (coupledStarMeasure C ι) := by
  have h : MemLp (fun x => ∑ f, c f * ∏ b, coupledStarFeatureFactor (f, false) b (x b))
      2 (coupledStarMeasure C ι) := by
    apply memLp_finsetSum
    intro f _
    exact (tensor_memLp_two C.blockMeasure (coupledStarFeatureFactor (f, false))
      (coupledStarFeatureFactor_memLp C (f, false))).const_mul (c f)
  have he : (fun x => ∑ f, c f * ∏ b, coupledStarFeatureFactor (f, false) b (x b)) =
      (fun x => starPolynomialEval P D c (coupledStarRight x)) := by
    funext x
    simp only [coupledStarFeatureFactor_prod, Bool.false_eq_true, ite_false, starPolynomialEval]
  rw [he] at h
  exact h

end EllipticLaw
