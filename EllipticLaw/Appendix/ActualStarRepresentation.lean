module

public import EllipticLaw.Appendix.OwnedStarMatrix

/-! # Appendix A.3: the actual determinant after replacing one independent owned star -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def replaceOwnedStarSample (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (a : Fin n)
    (ω0 : SampleSpace P D n) (ω : StarCoordinates P D (Fin n)) : SampleSpace P D n :=
  (Function.update ω0.1 a ω.1, fun e => if e.1.1 = a then ω.2 e.1.2 else ω0.2 e)

theorem actual_ownedStarMatrix (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n))
    (a : Fin n) (z : ℂ) (ω0 : SampleSpace P D n) (ω : StarCoordinates P D (Fin n)) :
    Matrix.scalar (Fin n) z - reciprocalMatrix P D S (replaceOwnedStarSample P D a ω0 ω) =
      ownedStarMatrix P D S (Matrix.scalar (Fin n) z - reciprocalMatrix P D S ω0) a z ω := by
  ext i j
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst i
    subst j
    simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar]
  · subst i
    by_cases haj : a < j
    · simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar, hj, haj, (ne_of_lt haj)]
    · have hja : j < a := lt_of_le_of_ne (le_of_not_gt haj) hj
      simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar, hj, haj, hja, Ne.symm hj]
  · subst j
    by_cases hai : a < i
    · simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar, hi, hai, lt_asymm hai]
    · have hia : i < a := lt_of_le_of_ne (le_of_not_gt hai) hi
      simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar, hi, hai, hia]
  · simp [ownedStarMatrix, reciprocalMatrix, replaceOwnedStarSample, Matrix.scalar, hi, hj]

theorem characteristicDeterminant_ownedStar_representation (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (S : Profile (Fin n)) (a : Fin n) (z : ℂ) (ω0 : SampleSpace P D n) :
    ∃ c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ, ∀ ω : StarCoordinates P D (Fin n),
      characteristicDeterminant (reciprocalMatrix P D S (replaceOwnedStarSample P D a ω0 ω)) z =
        starPolynomialEval P D c ω := by
  obtain ⟨c, hc⟩ := ownedStarMatrix_restricted_representation P D S
    (Matrix.scalar (Fin n) z - reciprocalMatrix P D S ω0) a z
  refine ⟨c, fun ω => ?_⟩
  rw [characteristicDeterminant, actual_ownedStarMatrix]
  exact hc ω

end EllipticLaw
