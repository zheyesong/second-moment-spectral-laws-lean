module

public import EllipticLaw.Appendix.AdmissibleStarSupportLaw
public import EllipticLaw.Appendix.ExpectedDeterminantTransport

/-! # Proposition 3.6 for general admissible laws on common supports

The constant is chosen from the two laws before choosing their coupling, the
matrix dimension, the profile, or the spectral shift. The coupling cost is the
paper's sum of pair and diagonal distances, and the exponent is `1/49`.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem admissible_law_determinant_transport (P : PairLaw) (D : DiagonalLaw)
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : StarSupportCoupling P D, C.target = L →
      C.pairDistance + C.diagonalDistance ≤ 1 →
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)) (z : ℂ),
        let U := fun x => normalizedLogDet
          (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsRight x))) z
        let V := fun x => normalizedLogDet
          (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsLeft x))) z
        Integrable (fun x => |U x - V x|) (coupledOwnedStarMeasure C n) ∧
          (∫ x, |U x - V x| ∂coupledOwnedStarMeasure C n) ≤
            K * (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) := by
  obtain ⟨A, hA, hSf, hSg⟩ := original_and_admissible_star_smallBall L hP hD hK
  refine ⟨Real.sqrt (starTransportSquareConstant P D) + 96 * A, ?_, ?_⟩
  · have := Real.sqrt_nonneg (starTransportSquareConstant P D)
    linarith
  · intro C hC hd n hn S z
    have hSgC := hSg
    rw [← hC] at hSgC
    exact determinant_transport_of_star_smallBall P D C A (by linarith) hd hSf hSgC n hn S z

end EllipticLaw
