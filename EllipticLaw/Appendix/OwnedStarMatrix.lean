module

public import EllipticLaw.Appendix.StarDeterminantRepresentation

/-! # Appendix A.3: the owned reciprocal star has exactly the restricted feature representation -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def ownedStarMatrix (S : Profile ι) (B : Matrix ι ι ℂ) (a : ι) (z : ℂ)
    (ω : StarCoordinates P D ι) : Matrix ι ι ℂ := fun i j =>
  if i = a then
    if j = a then z - (Real.sqrt (S a a) : ℂ) * D.label ω.1
    else if a < j then -(Real.sqrt (S a j) : ℂ) * P.U (ω.2 j) else B a j
  else if j = a then
    if a < i then -(Real.sqrt (S i a) : ℂ) * P.V (ω.2 i) else B i a
  else B i j

theorem ownedStarMatrix_restricted_representation (S : Profile ι) (B : Matrix ι ι ℂ) (a : ι) (z : ℂ) :
    ∃ c : StarFeatureIndex ι P.dim D.dim → ℂ, ∀ ω,
      (ownedStarMatrix P D S B a z ω).det = starPolynomialEval P D c ω := by
  apply determinant_restrictedStar_representation P D (ownedStarMatrix P D S B a z) B a z
    ((-(Real.sqrt (S a a) : ℂ)) • D.label)
    (fun j => if a < j then 0 else B a j)
    (fun j => if a < j then -(Real.sqrt (S a j) : ℂ) else 0)
    (fun k => if a < k then 0 else B k a)
    (fun k => if a < k then -(Real.sqrt (S k a) : ℂ) else 0)
  · intro ω
    simp only [ownedStarMatrix, ite_true, LinearMap.smul_apply, smul_eq_mul]
    ring
  · intro j hj ω
    by_cases haj : a < j
    · simp [ownedStarMatrix, hj, haj]
    · simp [ownedStarMatrix, hj, haj]
  · intro k hk ω
    by_cases hak : a < k
    · simp [ownedStarMatrix, hk, hak]
    · simp [ownedStarMatrix, hk, hak]
  · intro ω i j hi hj
    simp [ownedStarMatrix, hi, hj]

end EllipticLaw
