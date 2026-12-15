module

public import EllipticLaw.Appendix.BoundedMatrixTransport

/-! # The bounded approximations retain the actual star polynomial and coefficient scale -/

@[expose] public section

noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.boundedApproximation_rho (P : PairLaw) (m : ℕ) :
    (P.boundedApproximation m).rho = P.rho := by
  simp only [PairLaw.rho, PairLaw.boundedApproximation_tau]

theorem starPolynomialEval_boundedApproximation (P : PairLaw) (D : DiagonalLaw) (m : ℕ)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (x : StarCoordinates P D ι) :
    starPolynomialEval (P.boundedApproximation m) (D.boundedApproximation m) c x =
      starPolynomialEval P D c x := by
  unfold starPolynomialEval
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  cases f <;> simp only [starFeatureValue, PairLaw.boundedApproximation_U,
    PairLaw.boundedApproximation_V, PairLaw.boundedApproximation_tau]
  rfl

theorem starPaperM_boundedApproximation (P : PairLaw) (D : DiagonalLaw) (m : ℕ)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperM (P.boundedApproximation m) (D.boundedApproximation m) c = starPaperM P D c := by
  unfold starPaperM starPaperMSq
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  cases f <;> rfl

theorem starMeasure_boundedApproximation (P : PairLaw) (D : DiagonalLaw) (m : ℕ)
    (ι : Type*) [Fintype ι] :
    starMeasure (P.boundedApproximation m) (D.boundedApproximation m) ι =
      (boundedStarSupportLaw P D m).starMeasure ι := rfl

end EllipticLaw
