module

public import EllipticLaw.Appendix.SupportLawStarSmallBall
public import EllipticLaw.Appendix.DeterminantTransport

/-! # Proposition 3.6 with a common density and mixed-moment bound

The constant is selected before the target law or its coupling. In particular,
it is uniform in arbitrary families on the same supports with the stated common
bounds; no preservation of the full real covariance and no target kappa bound
is required for the transport argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_envelope_determinant_transport (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hOriginal : HasStarLawEnvelope (originalStarSupportLaw P D) B M) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : StarSupportCoupling P D,
      HasStarLawEnvelope C.target B M → C.pairDistance+C.diagonalDistance ≤ 1 →
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)) (z : ℂ),
        let U := fun x => normalizedLogDet
          (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsRight x))) z
        let V := fun x => normalizedLogDet
          (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsLeft x))) z
        Integrable (fun x => |U x-V x|) (coupledOwnedStarMeasure C n) ∧
          (∫ x, |U x-V x| ∂coupledOwnedStarMeasure C n) ≤
            K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨A,hA,hSB⟩ := supportLaw_star_full_smallBall_uniform P D B hM
  refine ⟨Real.sqrt (starTransportSquareConstant P D)+96*A,?_,?_⟩
  · have := Real.sqrt_nonneg (starTransportSquareConstant P D)
    linarith
  · intro C hL hd n hn S z
    have hSf : ∀ (k : ℕ) (c : StarFeatureIndex (Fin k) P.dim D.dim → ℂ), c≠0 →
        HasPowerSmallBall (starMeasure P D (Fin k))
          (fun x => starPolynomialEval P D c x/(starPaperM P D c:ℂ)) A (1/48) := by
      intro k c hc
      exact hSB c hc (originalStarSupportLaw P D) hOriginal
    have hSg : ∀ (k : ℕ) (c : StarFeatureIndex (Fin k) P.dim D.dim → ℂ), c≠0 →
        HasPowerSmallBall (C.target.starMeasure (Fin k))
          (fun x => starPolynomialEval P D c x/(starPaperM P D c:ℂ)) A (1/48) := by
      intro k c hc
      exact hSB c hc C.target hL
    exact determinant_transport_of_star_smallBall P D C A (by linarith) hd hSf hSg n hn S z

end EllipticLaw
