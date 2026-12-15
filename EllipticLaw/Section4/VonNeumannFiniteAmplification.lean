module
public import EllipticLaw.Section4.FiniteHilbertDiagonal
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Finite matrices over a concrete von Neumann algebra form a concrete von Neumann algebra -/
@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vonNeumannFiniteAmplification (A : VonNeumannAlgebra H) : VonNeumannAlgebra (FiniteHilbertSum ι H) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.range (fun Y : A.commutant.toStarSubalgebra => hilbertDiagonalOperator (ι := ι) (Y : H →L[ℂ] H)))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

instance vonNeumannFiniteAmplification_isClosed (A : VonNeumannAlgebra H) :
    IsClosed ((vonNeumannFiniteAmplification (ι := ι) A).toStarSubalgebra :
      Set (FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H)) :=
  Set.isClosed_centralizer _

theorem vonNeumannFiniteAmplification_mem_iff (A : VonNeumannAlgebra H)
    (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) :
    T ∈ vonNeumannFiniteAmplification A ↔ ∀ i j, hilbertOperatorEntry T i j ∈ A := by
  constructor
  · intro hT i j
    rw [← A.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro Y hY
    have h := (StarSubalgebra.mem_centralizer_iff ℂ).mp hT
      (hilbertDiagonalOperator Y) (Set.mem_range_self (⟨Y, hY⟩ : A.commutant.toStarSubalgebra))
    have he := congrArg (fun V => hilbertOperatorEntry V i j) h.1
    rw [hilbertOperatorEntry_diagonal_mul, hilbertOperatorEntry_mul_diagonal] at he
    exact he
  · intro hT
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨Y, rfl⟩
    have hcomm (Z : H →L[ℂ] H) (hZ : Z ∈ A.commutant) :
        hilbertDiagonalOperator Z * T = T * hilbertDiagonalOperator Z := by
      apply hilbertOperator_ext
      intro i j
      rw [hilbertOperatorEntry_diagonal_mul, hilbertOperatorEntry_mul_diagonal]
      exact ((VonNeumannAlgebra.mem_commutant_iff.mp hZ) _ (hT i j)).symm
    refine ⟨hcomm Y Y.property, ?_⟩
    rw [hilbertDiagonalOperator_star]
    exact hcomm (star (Y : H →L[ℂ] H)) (star_mem Y.property)

theorem vonNeumannFiniteAmplification_block_mem (A : VonNeumannAlgebra H)
    (X : Matrix ι ι A.toStarSubalgebra) :
    hilbertBlockOperator (fun i j => (X i j : H →L[ℂ] H)) ∈ vonNeumannFiniteAmplification (ι := ι) A := by
  apply (vonNeumannFiniteAmplification_mem_iff A _).mpr
  intro i j
  rw [hilbertOperatorEntry_block]
  exact (X i j).property

end EllipticLaw.Section4
