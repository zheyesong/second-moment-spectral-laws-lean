module

public import EllipticLaw.Appendix.SmoothedCovariance

/-! # Appendix A.5: the operator-norm covariance error tends to zero -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def covarianceOperatorError (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A - B)‖

theorem covarianceOperatorError_nonneg (A B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ covarianceOperatorError A B := norm_nonneg _

theorem covarianceOperatorError_eq_zero_iff (A B : Matrix (Fin d) (Fin d) ℝ) :
    covarianceOperatorError A B = 0 ↔ A = B := by
  unfold covarianceOperatorError
  rw [norm_eq_zero]
  constructor
  · intro h
    have he : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B := by
      rw [← sub_eq_zero, ← map_sub]
      exact h
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective he
  · intro h
    simp only [h, sub_self, map_zero]

theorem covarianceOperatorError_continuous (B : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => covarianceOperatorError A B) := by
  have hc : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (hc.comp (continuous_id.sub continuous_const)).norm

theorem PairLaw.smoothedTruncation_covariance_operator_error_tendsto (P : PairLaw) :
    Tendsto (fun m => covarianceOperatorError (coordinateCovariance (P.smoothedTruncationLaw m))
      (coordinateCovariance P.law)) atTop (nhds 0) := by
  have h := (covarianceOperatorError_continuous (coordinateCovariance P.law)).continuousAt.tendsto.comp
    P.smoothedTruncation_covariance_tendsto
  simpa only [Function.comp_def, covarianceOperatorError, sub_self, map_zero, norm_zero] using h

end EllipticLaw
