module

public import EllipticLaw.Section4.CStarMatrixEntryMap
public import EllipticLaw.Section4.FockMatrixModel
public import EllipticLaw.Section4.HermitizedBlockInverse
public import EllipticLaw.Section4.HermitizedFockDyson

/-! # The profile C-star matrix and its concrete Hermitized Fock pencil -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

theorem cstarMatrix_sum_apply {β J C : Type*} [AddCommMonoid C] (s : Finset β)
    (F : β → CStarMatrix J J C) (i j : J) :
    (∑ b ∈ s, F b) i j = ∑ b ∈ s, F b i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [Finset.sum_insert hb, CStarMatrix.add_apply, ih]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def fockProfileOperatorEmbedding : FockProfileMatrixAlgebra ι →⋆ₐ[ℂ]
    FockOperatorMatrix ι ((ι × ι) × Bool) :=
  cstarMatrixEntryMap (fockCircularCStarAlgebra (ι × ι)).subtype

theorem fockProfileOperatorEmbedding_apply (X : FockProfileMatrixAlgebra ι) (i j : ι) :
    fockProfileOperatorEmbedding X i j = (X i j : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) := rfl

theorem fockProfileOperatorEmbedding_deformed_entry (S : Profile ι) (d : ι → ℂ) (i j : ι) :
    fockProfileOperatorEmbedding (fockDeformedMatrix S d) i j =
      (if i = j then d i • (1 : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) else 0) +
        (Real.sqrt (S i j) : ℂ) • fockCircular (i,j) := by
  change (((if i = j then algebraMap ℂ (FockProfileAlgebra ι) (d i) else 0) +
    (Real.sqrt (S i j) : ℂ) • fockCircularGenerator (i,j) : FockProfileAlgebra ι) :
      CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) = _
  by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one, fockCircularGenerator_coe] <;>
    exact RCLike.real_smul_eq_coe_smul (K := ℂ)
      (E := CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) _ _

theorem hermitizedFockPencil_upper_right (S : Profile ι) (d : ι → ℂ) (i j : ι) :
    fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) (Sum.inl i) (Sum.inr j) =
      fockProfileOperatorEmbedding (fockDeformedMatrix S d) i j := by
  rw [fockProfileOperatorEmbedding_deformed_entry]
  simp [fockLinearPencil, scalarMatrixTensor_apply, cstarMatrix_sum_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, hermitizedCreationCoefficient,
    hermitizedDiagonalField, Matrix.single_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    ite_and, fockCircular, smul_add, Finset.sum_add_distrib, add_comm]

theorem hermitizedFockPencil_left_left (S : Profile ι) (d : ι → ℂ) (i j : ι) :
    fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) (Sum.inl i) (Sum.inl j) = 0 := by
  simp [fockLinearPencil, scalarMatrixTensor_apply, cstarMatrix_sum_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, hermitizedCreationCoefficient,
    hermitizedDiagonalField, Matrix.single_apply, Matrix.conjTranspose_apply]

theorem hermitizedFockPencil_right_right (S : Profile ι) (d : ι → ℂ) (i j : ι) :
    fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) (Sum.inr i) (Sum.inr j) = 0 := by
  simp [fockLinearPencil, scalarMatrixTensor_apply, cstarMatrix_sum_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, hermitizedCreationCoefficient,
    hermitizedDiagonalField, Matrix.single_apply, Matrix.conjTranspose_apply]

theorem hermitizedFockPencil_eq_profile_hermitization (S : Profile ι) (d : ι → ℂ) :
    fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) =
      cstarHermitization (fockProfileOperatorEmbedding (fockDeformedMatrix S d)) := by
  apply CStarMatrix.ext
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact hermitizedFockPencil_left_left S d i j
    | inr j => exact hermitizedFockPencil_upper_right S d i j
  | inr i =>
    cases v with
    | inl j =>
      have h := congrArg (fun X : FockOperatorMatrix (HermitizedSite ι) ((ι × ι) × Bool) => X (Sum.inr i) (Sum.inl j))
        (fockLinearPencil_star (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) (hermitizedDiagonalField_selfAdjoint d))
      change star (fockLinearPencil (hermitizedDiagonalField d) (hermitizedCreationCoefficient S) (Sum.inl j) (Sum.inr i)) = _ at h
      rw [hermitizedFockPencil_upper_right] at h
      exact h.symm
    | inr j => exact hermitizedFockPencil_right_right S d i j

end EllipticLaw.Section4
