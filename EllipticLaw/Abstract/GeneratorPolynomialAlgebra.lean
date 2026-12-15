module

public import EllipticLaw.Abstract.FreeMarginalUniqueness
public import EllipticLaw.Abstract.StarWordPolynomial

/-! # The unital algebra of polynomials in one generator and its adjoint -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type*} [CStarAlgebra A]

def generatorPolynomialAlgebra (X : A) : Subalgebra ℂ A where
  carrier := {x | ∃ P : WordPolynomial Bool, wordPolynomialEval (starLetter X) P = x}
  zero_mem' := ⟨[], rfl⟩
  one_mem' := ⟨[(1, [])], by simp [wordPolynomialEval, wordEval]⟩
  add_mem' := by
    rintro x y ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P ++ Q, wordPolynomialEval_append _ _ _⟩
  mul_mem' := by
    rintro x y ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨wordPolynomialMul P Q, wordPolynomialEval_mul _ _ _⟩
  algebraMap_mem' t := ⟨[(t, [])], by simp [wordPolynomialEval, wordEval,
    Algebra.algebraMap_eq_smul_one]⟩

theorem generator_mem_polynomialAlgebra (X : A) : X ∈ generatorPolynomialAlgebra X :=
  ⟨[(1, [false])], by simp [wordPolynomialEval, wordEval, starLetter]⟩

theorem generator_star_mem_polynomialAlgebra (X : A) : star X ∈ generatorPolynomialAlgebra X :=
  ⟨[(1, [true])], by simp [wordPolynomialEval, wordEval, starLetter]⟩

theorem generatorPolynomialAlgebra_le (X : A) (S : Subalgebra ℂ A)
    (hX : X ∈ S) (hXstar : star X ∈ S) : generatorPolynomialAlgebra X ≤ S := by
  rintro x ⟨P, rfl⟩
  apply wordPolynomialEval_mem_subalgebra
  intro b
  cases b
  · exact hX
  · exact hXstar

theorem generatorPolynomialAlgebra_eq_adjoin (X : A) :
    generatorPolynomialAlgebra X = Algebra.adjoin ℂ {X, star X} := by
  apply le_antisymm
  · apply generatorPolynomialAlgebra_le
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact generator_mem_polynomialAlgebra _
    · exact generator_star_mem_polynomialAlgebra X

end EllipticLaw.Abstract
