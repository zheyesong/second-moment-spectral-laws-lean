module

public import EllipticLaw.Section3TwoLawSiteTransport
public import EllipticLaw.Section3ExpectedTransport

/-! # Expected logarithmic transport uniform over both laws in the envelope -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_both_laws_expected_logDet_transport (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : StarSupportLaw P D) (hL : HasStarLawEnvelope L B M)
      (hK : ‖∫ x, P.U x*conj (P.V x) ∂L.pairMeasure‖ < 1),
      let P0 := L.toPairLaw ⟨B,hL.1⟩ hK
      let D0 := L.toDiagonalLaw ⟨B,hL.2.1⟩
      ∀ C : StarSupportCoupling P0 D0, HasStarLawEnvelope C.target B M →
        C.pairDistance+C.diagonalDistance ≤ 1 → ∀ (n : ℕ), 0 < n →
        ∀ (S : Profile (Fin n)), (∀ i j, S i j=S j i) → ∀ (z : ℂ),
          (fun w => characteristicDeterminant (reciprocalMatrix P0 D0 S w) z)≠0 →
          let Y := fun w => normalizedLogDet (reciprocalMatrix P0 D0 S w) z
          Integrable Y (C.target.sampleMeasure n) ∧
            |(∫ w, Y w ∂C.target.sampleMeasure n)-(∫ w, Y w ∂sampleMeasure P0 D0 n)| ≤
              K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨K,hK,hTransport⟩ := uniform_both_laws_site_determinant_transport P D B hM
  refine ⟨K,hK,?_⟩
  intro L hL hKappa P0 D0 C hC hd n hn S hsym z hne
  have hi := (determinant_log_integrability_of_nonzero P0 D0 S hsym z hne).2.div_const (n:ℝ)
  have hh := hTransport L hL hKappa C hC hd n hn S z
  exact expected_logDet_transport_from_site P0 D0 C S z
    (by simpa only [normalizedLogDet,Fintype.card_fin] using! hi) hh.1 hh.2

end EllipticLaw
