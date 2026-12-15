module

public import EllipticLaw.Appendix.BoundedMatrixTransport

/-! # The actual bounded-approximation limit argument of Section 3

The approximation error is uniform in matrix size. Only sufficiently late
approximation indices are needed; no finite initial modification is assumed.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem approximation_transfer_eventually {e : ℕ → ℝ} {em : ℕ → ℕ → ℝ} {δ : ℕ → ℝ}
    (he : ∀ n, 0 ≤ e n)
    (htriangle : ∀ᶠ m in atTop, ∀ n, e n ≤ δ m + em m n)
    (happrox : ∀ m, Tendsto (em m) atTop (nhds 0))
    (htransport : Tendsto δ atTop (nhds 0)) : Tendsto e atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun n => hb.trans_le (he n))
  · intro ε hε
    have hd : ∀ᶠ m in atTop, δ m < ε / 2 :=
      (tendsto_order.mp htransport).2 _ (by linarith)
    obtain ⟨m, hm, ht⟩ := (hd.and htriangle).exists
    filter_upwards [(tendsto_order.mp (happrox m)).2 (ε / 2) (by linarith)] with n hn
    linarith [ht n]

theorem boundedApproximation_expected_potential_transfer (P : PairLaw) (D : DiagonalLaw)
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    (z : ℂ) (hz : z ≠ 0) (U A : ℝ) (hA : 0 ≤ A)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hfixed : ∀ m, Tendsto (fun n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix (P.boundedApproximation m) (D.boundedApproximation m) (S n) ω) z - U|
        ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) (n + 1)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, |normalizedLogDet (reciprocalMatrix P D (S n) ω) z - U|
      ∂sampleMeasure P D (n + 1)) atTop (nhds 0) := by
  apply approximation_transfer_eventually
    (δ := boundedMatrixTransportRate P D A)
    (em := fun m n => ∫ ω,
      |normalizedLogDet (reciprocalMatrix (P.boundedApproximation m) (D.boundedApproximation m) (S n) ω) z - U|
        ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) (n + 1))
  · intro n
    exact integral_nonneg (fun _ => abs_nonneg _)
  · filter_upwards [boundedApproximation_expected_error_transport P D A hA hSf hSg] with m hm
    intro n
    exact hm (n + 1) (by omega) (S n) (hsym n) z hz U
  · exact hfixed
  · exact boundedMatrixTransportRate_tendsto P D A

end EllipticLaw
