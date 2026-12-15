module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! # Coordinates and block operators on a finite Hilbert direct sum -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev FiniteHilbertSum (ι H : Type*) [Fintype ι] [NormedAddCommGroup H] := PiLp 2 (fun _ : ι => H)

def hilbertCoordinateEmbedding (i : ι) : H →L[ℂ] FiniteHilbertSum ι H :=
  ({ toLinearMap := (WithLp.linearEquiv 2 ℂ (ι → H)).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : ι => H) i)
     norm_map' := fun x => by
       change ‖PiLp.single (β := fun _ : ι => H) 2 i x‖ = ‖x‖
       exact PiLp.norm_single 2 (fun _ : ι => H) i x } :
    H →ₗᵢ[ℂ] FiniteHilbertSum ι H).toContinuousLinearMap

def hilbertCoordinateProjection (i : ι) : FiniteHilbertSum ι H →L[ℂ] H := PiLp.proj 2 (fun _ : ι => H) i

@[simp] theorem hilbertCoordinateEmbedding_apply (i : ι) (x : H) (j : ι) :
    hilbertCoordinateEmbedding i x j = if j = i then x else 0 := by
  change (PiLp.single (β := fun _ : ι => H) 2 i x) j = if j = i then x else 0
  by_cases h : j = i
  · subst j
    rw [PiLp.single_eq_same, if_pos rfl]
  · rw [PiLp.single_eq_of_ne 2 h, if_neg h]

@[simp] theorem hilbertCoordinateProjection_apply (i : ι) (x : FiniteHilbertSum ι H) :
    hilbertCoordinateProjection i x = x i := rfl

theorem finiteHilbertSum_eq_sum_coordinates (x : FiniteHilbertSum ι H) :
    x = ∑ i, hilbertCoordinateEmbedding i (x i) := by
  apply PiLp.ext
  intro j
  simp [WithLp.ofLp_sum, Finset.sum_apply]

def hilbertOperatorEntry (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) (i j : ι) : H →L[ℂ] H :=
  (hilbertCoordinateProjection i).comp (T.comp (hilbertCoordinateEmbedding j))

def hilbertBlockOperator (X : Matrix ι ι (H →L[ℂ] H)) : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H :=
  ∑ i, ∑ j, (hilbertCoordinateEmbedding i).comp ((X i j).comp (hilbertCoordinateProjection j))

theorem hilbertBlockOperator_apply (X : Matrix ι ι (H →L[ℂ] H)) (x : FiniteHilbertSum ι H) (i : ι) :
    hilbertBlockOperator X x i = ∑ j, X i j (x j) := by
  simp [hilbertBlockOperator, ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]

theorem hilbertOperatorEntry_block (X : Matrix ι ι (H →L[ℂ] H)) (i j : ι) :
    hilbertOperatorEntry (hilbertBlockOperator X) i j = X i j := by
  ext x
  simp [hilbertOperatorEntry, ContinuousLinearMap.comp_apply, hilbertBlockOperator_apply, apply_ite]

theorem hilbertOperator_ext {T U : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H}
    (h : ∀ i j, hilbertOperatorEntry T i j = hilbertOperatorEntry U i j) : T = U := by
  ext x i
  conv_lhs => rw [finiteHilbertSum_eq_sum_coordinates x]
  conv_rhs => rw [finiteHilbertSum_eq_sum_coordinates x]
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun V : H →L[ℂ] H => V (x j)) (h i j)

theorem hilbertBlockOperator_entries (T : FiniteHilbertSum ι H →L[ℂ] FiniteHilbertSum ι H) :
    hilbertBlockOperator (fun i j => hilbertOperatorEntry T i j) = T := by
  apply hilbertOperator_ext
  intro i j
  exact hilbertOperatorEntry_block _ i j

theorem hilbertCoordinateEmbedding_inner (i : ι) (x : H) (y : FiniteHilbertSum ι H) :
    inner ℂ (hilbertCoordinateEmbedding i x) y = inner ℂ x (y i) := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ j : ι, if j = i then inner ℂ x (y i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [hilbertCoordinateEmbedding_apply, h]
    _ = _ := by simp

theorem hilbertCoordinateEmbedding_adjoint (i : ι) :
    ContinuousLinearMap.adjoint (hilbertCoordinateEmbedding i : H →L[ℂ] FiniteHilbertSum ι H) =
      hilbertCoordinateProjection i := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hilbertCoordinateEmbedding_inner i x y

end EllipticLaw.Section4
