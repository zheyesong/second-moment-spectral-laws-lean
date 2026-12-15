module
public import EllipticLaw.Section4.FiniteHilbertBlocks

/-! # The full block matrix star algebra of a finite Hilbert sum -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hilbertCoordinateProjection_adjoint (i : ι) :
    ContinuousLinearMap.adjoint (hilbertCoordinateProjection i : FiniteHilbertSum ι H →L[ℂ] H) =
      hilbertCoordinateEmbedding i := by
  rw [← hilbertCoordinateEmbedding_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem hilbertOperatorEntry_mul (T U : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) (i j : ι) :
    hilbertOperatorEntry (T * U) i j = ∑ k, hilbertOperatorEntry T i k * hilbertOperatorEntry U k j := by
  ext x
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
  change (T (U (hilbertCoordinateEmbedding j x))) i =
    ∑ k, hilbertOperatorEntry T i k (hilbertOperatorEntry U k j x)
  calc
    _ = hilbertBlockOperator (fun i j => hilbertOperatorEntry T i j) (U (hilbertCoordinateEmbedding j x)) i := by
      rw [hilbertBlockOperator_entries]
    _ = _ := hilbertBlockOperator_apply _ _ i

theorem hilbertOperatorEntry_star (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) (i j : ι) :
    hilbertOperatorEntry (star T) i j = star (hilbertOperatorEntry T j i) := by
  change (hilbertCoordinateProjection i).comp ((ContinuousLinearMap.adjoint T).comp (hilbertCoordinateEmbedding j)) =
    ContinuousLinearMap.adjoint ((hilbertCoordinateProjection j).comp (T.comp (hilbertCoordinateEmbedding i)))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hilbertCoordinateProjection_adjoint, hilbertCoordinateEmbedding_adjoint]
  rfl

def hilbertMatrixRepresentation :
    CStarMatrix ι ι (H →L[ℂ] H) →⋆ₐ[ℂ] (FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) where
  toFun := fun X => hilbertBlockOperator (fun i j => X i j)
  map_one' := by
    apply hilbertOperator_ext
    intro i j
    rw [hilbertOperatorEntry_block]
    ext x
    by_cases h : i = j <;> simp [hilbertOperatorEntry, ContinuousLinearMap.comp_apply, h, CStarMatrix.one_apply]
  map_mul' := by
    intro X Y
    apply hilbertOperator_ext
    intro i j
    rw [hilbertOperatorEntry_block, hilbertOperatorEntry_mul]
    simp only [hilbertOperatorEntry_block, CStarMatrix.mul_apply]
  map_zero' := by
    ext x i
    simp [hilbertBlockOperator_apply]
  map_add' := by
    intro X Y
    ext x i
    simp [hilbertBlockOperator_apply, map_add, Finset.sum_add_distrib]
  commutes' := by
    intro c
    apply hilbertOperator_ext
    intro i j
    rw [hilbertOperatorEntry_block]
    ext x
    by_cases h : i = j <;> simp [hilbertOperatorEntry, ContinuousLinearMap.comp_apply, h,
      Algebra.algebraMap_eq_smul_one, CStarMatrix.one_apply]
  map_star' := by
    intro X
    apply hilbertOperator_ext
    intro i j
    rw [hilbertOperatorEntry_block, hilbertOperatorEntry_star, hilbertOperatorEntry_block, CStarMatrix.star_apply]

theorem hilbertMatrixRepresentation_injective : Function.Injective (hilbertMatrixRepresentation (ι := ι) (H := H)) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  have hh := congrArg (fun T => hilbertOperatorEntry T i j) h
  simpa only [hilbertMatrixRepresentation, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, hilbertOperatorEntry_block] using hh

theorem hilbertMatrixRepresentation_surjective : Function.Surjective (hilbertMatrixRepresentation (ι := ι) (H := H)) := by
  intro T
  refine ⟨CStarMatrix.ofMatrix (fun i j => hilbertOperatorEntry T i j), ?_⟩
  exact hilbertBlockOperator_entries T

end EllipticLaw.Section4
