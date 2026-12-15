module

public import EllipticLaw.Appendix.ActiveGramKernel
public import EllipticLaw.Appendix.MatchingSupportExpansion

/-!
# Appendix A.1: dependence on the three pair moments

The exact finite second moment is determined by `tau`, `gamma`, and `kappa`.
In particular it does not depend on higher pair moments or on the shape of
the centered variance-one diagonal law.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}

theorem activeGramKernel_congr (P Q : PairLaw) (hγ : P.gamma = Q.gamma)
    (hκ : P.kappa = Q.kappa) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) (σ π : Equiv.Perm (Fin n)) :
    activeGramKernel P S B σ π = activeGramKernel Q S B σ π := by
  simp only [activeGramKernel, supportPairKernel, hγ, hκ]

/-- A finite, integral-free formula for each active coefficient. Its remaining
grouping by independent cycle reversals yields the shorter cycle product. -/
theorem activeSupportWeight_eq_gram_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (B : Finset (MatrixBlockIndex n)) :
    (activeSupportWeight P D S B : ℂ) =
      ∑ ρ : ActiveCyclePermutation B, ∑ η : ActiveCyclePermutation B,
        (((Equiv.Perm.sign ρ.1 : ℤ) : ℂ) * conj ((Equiv.Perm.sign η.1 : ℤ) : ℂ)) *
          activeGramKernel P S B
            (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))
            (η.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) := by
  unfold activeSupportWeight activeCyclePolynomial
  rw [finite_sum_second_moment]
  · apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro η _
    rw [ρ.property.active_tensor_gram_eq_kernel P D S hS η.property]
  · intro ρ η
    exact activeBlockTensor_gram_integrable (matrixBlockMeasure P D n) _ _ B
      (matrixBlockFactor_memLp P D S 0 _) (matrixBlockFactor_memLp P D S 0 _)

theorem activeSupportWeight_congr (P Q : PairLaw) (D E : DiagonalLaw)
    (hγ : P.gamma = Q.gamma) (hκ : P.kappa = Q.kappa)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (B : Finset (MatrixBlockIndex n)) :
    activeSupportWeight P D S B = activeSupportWeight Q E S B := by
  apply Complex.ofReal_injective
  rw [activeSupportWeight_eq_gram_sum P D S hS B, activeSupportWeight_eq_gram_sum Q E S hS B]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro η _
  rw [activeGramKernel_congr P Q hγ hκ]

theorem activeVertexWeight_congr (P Q : PairLaw) (D E : DiagonalLaw)
    (hγ : P.gamma = Q.gamma) (hκ : P.kappa = Q.kappa)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (I : Finset (Fin n)) :
    activeVertexWeight P D S I = activeVertexWeight Q E S I := by
  unfold activeVertexWeight
  apply Finset.sum_congr rfl
  intro B _
  exact activeSupportWeight_congr P Q D E hγ hκ S hS B

/-- Exact finite-dimensional universality of the determinant second moment
under matching `tau`, centered-product variance, and conjugated covariance. -/
theorem secondMoment_eq_of_pair_moments (P Q : PairLaw) (D E : DiagonalLaw)
    (hτ : P.tau = Q.tau) (hγ : P.gamma = Q.gamma) (hκ : P.kappa = Q.kappa)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      secondMoment (sampleMeasure Q E n) (reciprocalMatrix Q E S) z := by
  rw [secondMoment_eq_matching_vertex_sum P D S hS hsym,
    secondMoment_eq_matching_vertex_sum Q E S hS hsym]
  apply Finset.sum_congr rfl
  intro I _
  rw [hτ, activeVertexWeight_congr P Q D E hγ hκ S hS I]

theorem secondMoment_diagonalLaw_independent (P : PairLaw) (D E : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      secondMoment (sampleMeasure P E n) (reciprocalMatrix P E S) z :=
  secondMoment_eq_of_pair_moments P P D E rfl rfl rfl S hS hsym z

end EllipticLaw
