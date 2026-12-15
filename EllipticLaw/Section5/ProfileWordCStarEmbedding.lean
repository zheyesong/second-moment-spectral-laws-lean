module

public import EllipticLaw.Section5.ProfileWordTraceConvergence
public import EllipticLaw.Section4.FockProfileOperatorEmbedding

/-! # The tree word operators are the actual profile C-star matrix generators -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem profileStarWordOperator_circular_entry (S : Profile ι) (a : ι → ℂ) (i j : ι) :
    profileStarWordOperator S a (.circular false) i j =
      (Real.sqrt (S i j) : ℂ) • fockCircular (i, j) := by
  simp [profileStarWordOperator, cstarMatrix_sum_apply, scalarMatrixTensor_apply,
    circularProfileCoefficient, Fintype.sum_prod_type, Matrix.single_apply, ite_and,
    fockLetter]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

theorem profileStarWordOperator_circular_embedding (S : Profile ι) (a : ι → ℂ) :
    profileStarWordOperator S a (.circular false) =
      fockProfileOperatorEmbedding (fockProfileMatrix S) := by
  apply CStarMatrix.ext
  intro i j
  rw [profileStarWordOperator_circular_entry]
  rfl

theorem profileStarWordOperator_circular_star (S : Profile ι) (a : ι → ℂ) :
    profileStarWordOperator S a (.circular true) =
      star (profileStarWordOperator S a (.circular false)) := by
  simp only [profileStarWordOperator]
  rw [star_sum (R := FockOperatorMatrix ι ((ι × ι) × Bool))]
  simp only [scalarMatrixTensor_star,
    circularProfileCoefficient, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  apply Finset.sum_congr rfl
  intro e _
  congr 1

theorem profileStarWordOperator_diagonal_embedding (S : Profile ι) (a : ι → ℂ) :
    profileStarWordOperator S a (.diagonal false) =
      fockProfileOperatorEmbedding (fockDiagonalMatrix a) := by
  apply CStarMatrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [profileStarWordOperator, scalarMatrixTensor_apply, fockProfileOperatorEmbedding_apply,
      fockDiagonalMatrix, Algebra.algebraMap_eq_smul_one]
  · simp [profileStarWordOperator, scalarMatrixTensor_apply, fockProfileOperatorEmbedding_apply,
      fockDiagonalMatrix, Matrix.diagonal_apply_ne _ hij, hij]

theorem profileStarWordOperator_diagonal_star (S : Profile ι) (a : ι → ℂ) :
    profileStarWordOperator S a (.diagonal true) =
      star (profileStarWordOperator S a (.diagonal false)) := by
  simp [profileStarWordOperator, scalarMatrixTensor_star]
  rfl

def profileCStarWordLetter (S : Profile ι) (a : ι → ℂ) : ProfileStarLetter →
    FockProfileMatrixAlgebra ι
  | .diagonal false => fockDiagonalMatrix a
  | .diagonal true => star (fockDiagonalMatrix a)
  | .circular false => fockProfileMatrix S
  | .circular true => star (fockProfileMatrix S)

theorem profileCStarWordLetter_embedding (S : Profile ι) (a : ι → ℂ) (c : ProfileStarLetter) :
    fockProfileOperatorEmbedding (profileCStarWordLetter S a c) =
      profileStarWordOperator S a c := by
  cases c with
  | diagonal b => cases b <;> simp only [profileCStarWordLetter, map_star,
      ← profileStarWordOperator_diagonal_embedding S a, ← profileStarWordOperator_diagonal_star S a]
  | circular b => cases b <;> simp only [profileCStarWordLetter, map_star,
      ← profileStarWordOperator_circular_embedding S a, ← profileStarWordOperator_circular_star S a]

def profileCStarWord (S : Profile ι) (a : ι → ℂ) (W : List ProfileStarLetter) :
    FockProfileMatrixAlgebra ι := (W.map (profileCStarWordLetter S a)).prod

theorem profileCStarWord_embedding (S : Profile ι) (a : ι → ℂ) (W : List ProfileStarLetter) :
    fockProfileOperatorEmbedding (profileCStarWord S a W) =
      matrixWordProduct (profileStarWordOperator S a) W := by
  induction W with
  | nil => exact map_one _
  | cons c W ih =>
    change fockProfileOperatorEmbedding (profileCStarWordLetter S a c * profileCStarWord S a W) = _
    rw [map_mul, profileCStarWordLetter_embedding, ih, matrixWordProduct]

theorem fockNormalizedMatrixTrace_eq_embedded_vacuum (X : FockProfileMatrixAlgebra ι) :
    fockNormalizedMatrixTrace X =
      Matrix.trace (fockMatrixExpectation (fockProfileOperatorEmbedding X)) / (Fintype.card ι : ℂ) := by
  rw [fockNormalizedMatrixTrace, matrixTraceState_apply, Matrix.trace, div_eq_mul_inv, mul_comm]
  rfl

theorem profileCStarWord_trace_eq_vacuumMoment (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) :
    fockNormalizedMatrixTrace (profileCStarWord S a W) = profileWordVacuumMoment S a W := by
  rw [fockNormalizedMatrixTrace_eq_embedded_vacuum, profileCStarWord_embedding]
  rfl

theorem profileCStarWord_trace_eq_treeValue (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ)
    (W : List ProfileStarLetter) :
    fockNormalizedMatrixTrace (profileCStarWord S a W) = profileWordTreeValue S a W := by
  rw [profileCStarWord_trace_eq_vacuumMoment, profileWordVacuumMoment_eq_treeValue S hS hSym]

end EllipticLaw.Section5
