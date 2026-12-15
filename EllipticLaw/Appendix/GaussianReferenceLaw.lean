module

public import EllipticLaw.Appendix.GaussianPairLift
public import EllipticLaw.Appendix.ReferencePartition
public import EllipticLaw.GaussianReduction

/-! # The actual elliptic Gaussian reference law and identities (3.2)--(3.3) -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def gaussianReferencePairLaw (tau : ℂ) (ht : ‖tau‖ < 1) : PairLaw where
  dim := 4
  dim_pos := by decide
  dim_le_four := le_refl _
  law := gaussianPairCoordinateLaw
  probability := inferInstance
  U := gaussianPairU
  V := gaussianPairV tau
  faithful := gaussianPair_faithful ht
  bounded_density := gaussianPairCoordinateLaw_bounded_density
  integrable_U := gaussianPairU_memLp.integrable (by norm_num)
  integrable_V := (gaussianPairV_memLp tau).integrable (by norm_num)
  centered_U := gaussianPairU_mean
  centered_V := gaussianPairV_mean tau
  square_integrable_U := memLp_norm_square_integrable gaussianPairU_memLp
  square_integrable_V := memLp_norm_square_integrable (gaussianPairV_memLp tau)
  variance_U := gaussianPairU_secondMoment
  variance_V := gaussianPairV_secondMoment ht
  mixed_integrable := memLp_norm_square_integrable (gaussianPairUV_memLp tau)
  tau_lt_one := by rw [gaussianPairUV_mean]; exact ht
  kappa_lt_one := by rw [gaussianPairU_conjV_mean]; norm_num

theorem gaussianReferencePairLaw_tau (tau : ℂ) (ht : ‖tau‖ < 1) :
    (gaussianReferencePairLaw tau ht).tau = tau := gaussianPairUV_mean tau

theorem gaussianReferencePairLaw_kappa (tau : ℂ) (ht : ‖tau‖ < 1) :
    (gaussianReferencePairLaw tau ht).kappa = 0 := gaussianPairU_conjV_mean tau

theorem gaussianReferencePairLaw_gamma (tau : ℂ) (ht : ‖tau‖ < 1) :
    (gaussianReferencePairLaw tau ht).gamma = 1 := by
  rw [PairLaw.gamma_eq, gaussianReferencePairLaw_tau]
  change (∫ x, ‖gaussianPairU x * gaussianPairV tau x‖ ^ 2 ∂gaussianPairCoordinateLaw) - ‖tau‖ ^ 2 = 1
  rw [gaussianPairUV_secondMoment ht]
  ring

theorem gaussianReference_secondMoment {n : ℕ} (tau : ℂ) (ht : ‖tau‖ < 1)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    secondMoment (sampleMeasure (gaussianReferencePairLaw tau ht) gaussianDiagonalLaw n)
      (reciprocalMatrix (gaussianReferencePairLaw tau ht) gaussianDiagonalLaw S) z =
        matchingPartition S tau z := by
  have hh := secondMoment_eq_matchingPartition_of_reference_moments (gaussianReferencePairLaw tau ht)
    gaussianDiagonalLaw (gaussianReferencePairLaw_kappa tau ht) (gaussianReferencePairLaw_gamma tau ht)
    S hS hsym z
  simpa only [gaussianReferencePairLaw_tau] using hh

theorem gaussianReduction_actual_reference (P : PairLaw) (D : DiagonalLaw) (S : ProfileSequence)
    (hτ : P.tau = (P.rho : ℂ)) {z : ℂ} (hz : z ∉ focalSegment P.rho) :
    Tendsto (fun n =>
      (Real.log (secondMoment (sampleMeasure P D (n + 1)) (reciprocalMatrix P D (S.S n)) z) -
        Real.log (secondMoment
          (sampleMeasure (gaussianReferencePairLaw P.tau P.tau_lt_one) gaussianDiagonalLaw (n + 1))
          (reciprocalMatrix (gaussianReferencePairLaw P.tau P.tau_lt_one) gaussianDiagonalLaw (S.S n)) z)) /
            (n + 1 : ℝ)) atTop (nhds 0) := by
  have he (n : ℕ) := gaussianReference_secondMoment P.tau P.tau_lt_one (S.S n)
    (S.stochastic n).nonneg (S.stochastic n).symmetric z
  simp_rw [he, hτ]
  exact gaussianReduction P D S hτ z hz

end EllipticLaw
