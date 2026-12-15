module
public import EllipticLaw.Section4.FockSpatialPotential
public import EllipticLaw.Section4.ConcreteCircularJointLaw

/-! # Literal entries of the circular profile matrix in the concrete amplification -/
@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockSpatialDeformedMatrix_entry (S : Profile ι) (a : ι → ℂ) (i j : ι)
    (x : CircularFockSpace (ι × ι)) :
    hilbertOperatorEntry (fockSpatialDeformedMatrix S a) i j x =
      (if i = j then a i • x else 0) + (Real.sqrt (S i j) : ℂ) • fockCircular (i,j) x := by
  have h := vonNeumannAmplificationMatrixMap_entry (fockCircularVonNeumannAlgebra (ι × ι))
    (fockProfileVonNeumannEmbedding (fockDeformedMatrix S a)) i j
  have hh := congrArg (fun T : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι) => T x) h
  change hilbertOperatorEntry (fockSpatialDeformedMatrix S a) i j x =
    ((fockDeformedMatrix S a i j : FockProfileAlgebra ι) :
      CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) x at hh
  rw [hh]
  simp only [fockDeformedMatrix, fockDiagonalMatrix, fockProfileMatrix, CStarMatrix.add_apply,
    CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    change (a i • x) + (Real.sqrt (S i i) : ℂ) • fockCircular (i,i) x = _
    rfl
  · simp only [if_neg hij]
    change (0 : CircularFockSpace (ι × ι)) + (Real.sqrt (S i j) : ℂ) • fockCircular (i,j) x = _
    rfl

end EllipticLaw.Section4
