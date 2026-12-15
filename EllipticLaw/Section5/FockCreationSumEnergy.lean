module

public import EllipticLaw.Section5.CStarDiagonalNorm

/-! # Exact square of a matrix-valued sum of orthogonal Fock creations -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem scalarMatrixTensor_sum_left {A : Type*} [Ring A] [Algebra ℂ A]
    (B : κ → Matrix ι ι ℂ) (x : A) :
    scalarMatrixTensor (∑ k, B k) x = ∑ k, scalarMatrixTensor (B k) x := by
  apply CStarMatrix.ext
  intro i j
  simp only [scalarMatrixTensor_apply, Matrix.sum_apply, Finset.sum_smul,
    cstarMatrix_sum_apply]

def taggedCreationSum (b : Bool) (B : κ → Matrix ι ι ℂ) : FockOperatorMatrix ι (κ × Bool) :=
  ∑ k, scalarMatrixTensor (B k) (fockCreation (k, b))

theorem taggedCreationSum_star_mul (b : Bool) (B : κ → Matrix ι ι ℂ) :
    star (taggedCreationSum b B) * taggedCreationSum b B =
      scalarMatrixTensor (∑ k, (B k).conjTranspose * B k) 1 := by
  have hOp (k l : κ) :
      star (fockCreation (k, b)) * fockCreation (l, b) =
        if k = l then (1 : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) else 0 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def, Prod.mk.injEq, and_true] using
      fockAnnihilation_creation (k, b) (l, b)
  unfold taggedCreationSum
  rw [star_sum (R := FockOperatorMatrix ι (κ × Bool)), Finset.sum_mul]
  simp_rw [Finset.mul_sum, scalarMatrixTensor_star, scalarMatrixTensor_mul, hOp]
  simp only [apply_ite (scalarMatrixTensor (A := CircularFockSpace κ →L[ℂ] CircularFockSpace κ) _), scalarMatrixTensor_zero_right,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (scalarMatrixTensor_sum_left (fun k => (B k).conjTranspose * B k)
    (1 : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)).symm

end EllipticLaw.Section5
