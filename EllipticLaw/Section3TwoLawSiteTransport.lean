module

public import EllipticLaw.Section3TwoLawUniformTransport
public import EllipticLaw.Appendix.OwnedStarSiteTransport

/-! # Uniform two-law transport on the actual independent-site coupling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_both_laws_site_determinant_transport (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ C : StarSupportCoupling P0 D0, HasStarLawEnvelope C.target B M →
        C.pairDistance+C.diagonalDistance ≤ 1 → ∀ (n : ℕ), 0 < n →
        ∀ (S : Profile (Fin n)) (z : ℂ),
          let U := fun x => normalizedLogDet (reciprocalMatrix P0 D0 S (coupledMatrixSampleRight x)) z
          let V := fun x => normalizedLogDet (reciprocalMatrix P0 D0 S (coupledMatrixSampleLeft x)) z
          Integrable (fun x => |U x-V x|) (coupledMatrixSampleMeasure C n) ∧
            (∫ x, |U x-V x| ∂coupledMatrixSampleMeasure C n) ≤
              K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨K,hK,hTransport⟩ := uniform_both_laws_determinant_transport P D B hM
  refine ⟨K,hK,?_⟩
  intro L hL hKappa P0 D0 C hC hd n hn S z
  exact site_logDet_transport_of_owned_bound C S z (hTransport L hL hKappa C hC hd n hn S z)

end EllipticLaw
