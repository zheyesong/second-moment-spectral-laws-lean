module

public import EllipticLaw.Section4.FockLinearPencil

/-! # The scalar-matrix Dyson equation from the actual Fock resolvent

This derives the equation from explicit branch compressions and the two-sided
inverse identity. A spectral parameter will subsequently ensure invertibility.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

def fockVacuumMatrixAddHom : Matrix ι ι ℂ →+ FockOperatorMatrix ι α where
  toFun := fockVacuumMatrixTensor
  map_zero' := scalarMatrixTensor_zero_left fockVacuumProjection
  map_add' M N := scalarMatrixTensor_add_left M N fockVacuumProjection

theorem fockVacuumMatrixTensor_sandwich (M N : Matrix ι ι ℂ) (R : FockOperatorMatrix ι α) :
    fockVacuumMatrixTensor M * R * fockVacuumMatrixTensor N =
      fockVacuumMatrixTensor (M * fockMatrixExpectation R * N) := by
  calc
    _ = (fockVacuumMatrixTensor M * fockVacuumMatrixTensor (1 : Matrix ι ι ℂ)) * R *
        (fockVacuumMatrixTensor 1 * fockVacuumMatrixTensor N) := by
      rw [fockVacuumMatrixTensor_mul, fockVacuumMatrixTensor_mul, mul_one, one_mul]
    _ = fockVacuumMatrixTensor M *
        (fockVacuumMatrixTensor 1 * R * fockVacuumMatrixTensor 1) * fockVacuumMatrixTensor N := by noncomm_ring
    _ = _ := by rw [fockMatrix_vacuum_corner, fockVacuumMatrixTensor_mul, fockVacuumMatrixTensor_mul]

/-- The actual inverse's vacuum expectation satisfies the matrix Dyson equation. -/
theorem fockLinearPencil_inverse_dyson (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (R : FockOperatorMatrix ι α)
    (hHR : fockLinearPencil D B * R = 1) (hRH : R * fockLinearPencil D B = 1) :
    (D - ∑ c : α, (B c).conjTranspose * fockMatrixExpectation R * B c) * fockMatrixExpectation R = 1 := by
  let P : FockOperatorMatrix ι α := fockMatrixRootProjection
  let H := fockLinearPencil D B
  let G := fockMatrixExpectation R
  let C := branchResolventSum (fun c : α => fockMatrixRightBranch (ι := ι) c)
    (fun c => star (fockMatrixRightBranch c)) R
  have hSchur := finite_branch_schur_complement
    (fun c : α => fockMatrixRightBranch (ι := ι) c) (fun c => star (fockMatrixRightBranch c)) P H R
    fockMatrixRootProjection_idempotent hHR hRH fockMatrixRightBranch_star_root
    fockMatrix_branch_resolution (fockLinearPencil_branch_cavity D B)
  have hSelfEnergy : P * H * C * H * P =
      fockVacuumMatrixTensor (∑ c : α, (B c).conjTranspose * G * B c) := by
    dsimp only [C, branchResolventSum]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    calc
      _ = ∑ c : α, (P * H * fockMatrixRightBranch c) * R *
          (star (fockMatrixRightBranch c) * H * P) := by
        apply Finset.sum_congr rfl
        intro c _
        noncomm_ring
      _ = ∑ c : α, fockVacuumMatrixTensor (B c).conjTranspose * R * fockVacuumMatrixTensor (B c) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [show P * H * fockMatrixRightBranch c = fockVacuumMatrixTensor (B c).conjTranspose from
          fockLinearPencil_root_branch D B c]
        rw [show star (fockMatrixRightBranch c) * H * P = fockVacuumMatrixTensor (B c) from
          fockLinearPencil_branch_root D B c]
      _ = ∑ c : α, fockVacuumMatrixTensor ((B c).conjTranspose * G * B c) := by
        simp only [fockVacuumMatrixTensor_sandwich, G]
      _ = _ := (map_sum (fockVacuumMatrixAddHom (ι := ι) (α := α)) _ Finset.univ).symm
  have hF : P * H * P - P * H * C * H * P =
      fockVacuumMatrixTensor (D - ∑ c : α, (B c).conjTranspose * G * B c) := by
    rw [show P * H * P = fockVacuumMatrixTensor D from fockLinearPencil_root_corner D B,
      hSelfEnergy]
    exact (map_sub (fockVacuumMatrixAddHom (ι := ι) (α := α)) D _).symm
  change (P * H * P - P * H * C * H * P) * (P * R * P) = P at hSchur
  rw [hF, show P * R * P = fockVacuumMatrixTensor G from fockMatrix_vacuum_corner R,
    fockVacuumMatrixTensor_mul] at hSchur
  change fockVacuumMatrixTensor ((D - ∑ c : α, (B c).conjTranspose * G * B c) * G) =
    fockVacuumMatrixTensor (1 : Matrix ι ι ℂ) at hSchur
  exact fockVacuumMatrixTensor_injective hSchur

/-- No solution of a Dyson equation is input: the resolvent is Ring.inverse of the
constructed bounded operator, and invertibility is the sole hypothesis. -/
theorem fockLinearPencil_ringInverse_dyson (D : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ)
    (hUnit : IsUnit (fockLinearPencil D B)) :
    let G := fockMatrixExpectation (Ring.inverse (fockLinearPencil D B))
    (D - ∑ c : α, (B c).conjTranspose * G * B c) * G = 1 := by
  exact fockLinearPencil_inverse_dyson D B _
    (Ring.mul_inverse_cancel _ hUnit) (Ring.inverse_mul_cancel _ hUnit)

end EllipticLaw.Section4
