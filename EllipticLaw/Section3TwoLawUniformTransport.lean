module

public import EllipticLaw.Appendix.ReferenceSupportLaw
public import EllipticLaw.Appendix.DeterminantTransport

/-! # One transport constant selected before either law

Both source and target range over a common density and mixed-moment envelope
on the fixed supports, with the fixed common mixed mean. No bound depends on
the choice of the source law inside that envelope.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem uniform_both_laws_determinant_transport (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ C : StarSupportCoupling P0 D0, HasStarLawEnvelope C.target B M →
        C.pairDistance+C.diagonalDistance ≤ 1 → ∀ (n : ℕ), 0 < n →
        ∀ (S : Profile (Fin n)) (z : ℂ),
          let U := fun x => normalizedLogDet
            (reciprocalMatrix P0 D0 S (assembleOwnedStars P0 D0 (coupledOwnedStarsRight x))) z
          let V := fun x => normalizedLogDet
            (reciprocalMatrix P0 D0 S (assembleOwnedStars P0 D0 (coupledOwnedStarsLeft x))) z
          Integrable (fun x => |U x-V x|) (coupledOwnedStarMeasure C n) ∧
            (∫ x, |U x-V x| ∂coupledOwnedStarMeasure C n) ≤
              K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨A,hA,hSB⟩ := supportLaw_star_full_smallBall_uniform P D B hM
  refine ⟨Real.sqrt (starTransportSquareConstant P D)+96*A,?_,?_⟩
  · linarith [Real.sqrt_nonneg (starTransportSquareConstant P D)]
  · intro L hL hK P0 D0 C hC hd n hn S z U V
    have hSf : ∀ (k : ℕ) (c : StarFeatureIndex (Fin k) P0.dim D0.dim → ℂ), c≠0 →
        HasPowerSmallBall (starMeasure P0 D0 (Fin k))
          (fun x => starPolynomialEval P0 D0 c x/(starPaperM P0 D0 c:ℂ)) A (1/48) := by
      intro k c hc
      simpa only [P0,D0,starMeasure_toSupportLaws,starPolynomialEval_toSupportLaws,
        starPaperM_toSupportLaws] using! hSB c hc L hL
    let T := L.restoreReference ⟨B,hL.1⟩ ⟨B,hL.2.1⟩ hK C.target
    have hT : HasStarLawEnvelope T B M :=
      L.restoreReference_envelope ⟨B,hL.1⟩ ⟨B,hL.2.1⟩ hK C.target hC
    have hSg : ∀ (k : ℕ) (c : StarFeatureIndex (Fin k) P0.dim D0.dim → ℂ), c≠0 →
        HasPowerSmallBall (C.target.starMeasure (Fin k))
          (fun x => starPolynomialEval P0 D0 c x/(starPaperM P0 D0 c:ℂ)) A (1/48) := by
      intro k c hc
      simpa only [P0,D0,starPolynomialEval_toSupportLaws,starPaperM_toSupportLaws] using!
        hSB c hc T hT
    have hh := determinant_transport_of_star_smallBall P0 D0 C A (by linarith) hd hSf hSg n hn S z
    have hConst : starTransportSquareConstant P0 D0=starTransportSquareConstant P D :=
      starTransportSquareConstant_toSupportLaws L ⟨B,hL.1⟩ ⟨B,hL.2.1⟩ hK
    simpa only [hConst] using! hh

end EllipticLaw
