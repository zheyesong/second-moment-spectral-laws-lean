module

public import EllipticLaw.Appendix.ExpectedDeterminantTransport

/-! # Applying global transport to the constructed bounded approximations -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem reciprocalMatrix_boundedApproximation (P : PairLaw) (D : DiagonalLaw) (m : ℕ)
    {n : ℕ} (S : Profile (Fin n)) (x : SampleSpace P D n) :
    reciprocalMatrix (P.boundedApproximation m) (D.boundedApproximation m) S x =
      reciprocalMatrix P D S x := by
  rfl

theorem boundedStarSupportLaw_sampleMeasure (P : PairLaw) (D : DiagonalLaw) (m n : ℕ) :
    (boundedStarSupportLaw P D m).sampleMeasure n =
      sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) n := rfl

def boundedMatrixTransportRate (P : PairLaw) (D : DiagonalLaw) (A : ℝ) (m : ℕ) : ℝ :=
  (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
    (P.approximationDistance m + D.approximationDistance m) ^ (1 / 49 : ℝ)

theorem boundedMatrixTransportRate_tendsto (P : PairLaw) (D : DiagonalLaw) (A : ℝ) :
    Tendsto (boundedMatrixTransportRate P D A) atTop (nhds 0) := by
  have hh : Tendsto (fun m => (P.approximationDistance m + D.approximationDistance m) ^ (1 / 49 : ℝ))
      atTop (nhds ((0 : ℝ) ^ (1 / 49 : ℝ))) :=
    (approximationDistance_sum_tendsto P D).rpow_const (Or.inr (by norm_num))
  have hzero : (0 : ℝ) ^ (1 / 49 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  simpa only [boundedMatrixTransportRate, hzero, mul_zero] using!
    hh.const_mul (Real.sqrt (starTransportSquareConstant P D) + 96 * A)

theorem boundedApproximation_expected_error_transport (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48)) :
    ∀ᶠ m in atTop, ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)),
      (∀ i j, S i j = S j i) → ∀ (z : ℂ), z ≠ 0 → ∀ u : ℝ,
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - u| ∂sampleMeasure P D n) ≤
        boundedMatrixTransportRate P D A m +
        ∫ ω, |normalizedLogDet (reciprocalMatrix (P.boundedApproximation m)
          (D.boundedApproximation m) S ω) z - u|
            ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) n := by
  filter_upwards [approximationDistance_sum_eventually_le_one P D] with m hm
  intro n hn S hsym z hz u
  have hd : (boundedStarSupportCoupling P D m).pairDistance +
      (boundedStarSupportCoupling P D m).diagonalDistance ≤ 1 := hm
  have hh := expected_error_transport_of_star_smallBall P D (boundedStarSupportCoupling P D m)
    A hA hd hSf (hSg m) n hn S hsym z hz u
  simpa only [boundedMatrixTransportRate, boundedStarSupportCoupling_pairDistance,
    boundedStarSupportCoupling_diagonalDistance, boundedStarSupportCoupling,
    boundedStarSupportLaw_sampleMeasure, reciprocalMatrix_boundedApproximation] using! hh

end EllipticLaw
