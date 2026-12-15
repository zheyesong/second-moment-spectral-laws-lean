module

public import EllipticLaw.Section4.MonomerMatchingPartition

/-! # An exact deletion recurrence for monomer covariance defects -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [LinearOrder ι]

def monomerCovarianceDefect (S : Profile ι) (m : ι → ℝ) (J : Finset ι) (i j : ι) : ℝ :=
  monomerMatchingPartition S m J * monomerMatchingPartition S m ((J.erase i).erase j) -
    monomerMatchingPartition S m (J.erase i) * monomerMatchingPartition S m (J.erase j)

theorem monomerCovarianceDefect_symm (S : Profile ι) (m : ι → ℝ) (J : Finset ι) (i j : ι) :
    monomerCovarianceDefect S m J i j = monomerCovarianceDefect S m J j i := by
  unfold monomerCovarianceDefect
  rw [Finset.erase_right_comm (s := J) (a := i) (b := j)]
  ring

theorem monomerCovarianceDefect_recurrence (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
    monomerCovarianceDefect S m J i j =
      S i j * monomerMatchingPartition S m ((J.erase i).erase j) ^ 2 -
        ∑ k ∈ (J.erase i).erase j, S i k * monomerCovarianceDefect S m (J.erase i) k j := by
  classical
  let Z := monomerMatchingPartition S m
  let A := J.erase i
  let B := A.erase j
  have hjA : j ∈ A := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hiJj : i ∈ J.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have h1 : Z J = m i * Z A + ∑ k ∈ A, S i k * Z (A.erase k) :=
    monomerMatchingPartition_delete S hsym m J i hi
  have h2 : Z (J.erase j) = m i * Z B + ∑ k ∈ B, S i k * Z (B.erase k) := by
    have hh := monomerMatchingPartition_delete S hsym m (J.erase j) i hiJj
    rw [Finset.erase_right_comm (s := J) (a := j) (b := i)] at hh
    exact hh
  have hSum : (∑ k ∈ B, S i k * Z (A.erase k)) + S i j * Z B =
      ∑ k ∈ A, S i k * Z (A.erase k) :=
    Finset.sum_erase_add A (fun k => S i k * Z (A.erase k)) hjA
  have hSumA : (∑ k ∈ B, S i k * (Z A * Z (B.erase k))) =
      Z A * ∑ k ∈ B, S i k * Z (B.erase k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hSumB : (∑ k ∈ B, S i k * (Z (A.erase k) * Z B)) =
      (∑ k ∈ B, S i k * Z (A.erase k)) * Z B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc
    _ = (m i * Z A + ((∑ k ∈ B, S i k * Z (A.erase k)) + S i j * Z B)) * Z B -
        Z A * (m i * Z B + ∑ k ∈ B, S i k * Z (B.erase k)) := by
      change Z J * Z B - Z A * Z (J.erase j) = _
      rw [h1, h2, hSum]
    _ = S i j * Z B ^ 2 - ∑ k ∈ B, S i k *
        (Z A * Z (B.erase k) - Z (A.erase k) * Z B) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hSumA, hSumB]
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      unfold monomerCovarianceDefect
      change Z A * Z (B.erase k) - Z (A.erase k) * Z B =
        Z A * Z ((A.erase k).erase j) - Z (A.erase k) * Z B
      simp only [B, Finset.erase_right_comm]

end EllipticLaw.Section4
