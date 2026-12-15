module

public import EllipticLaw.Section5.ProfileCreationEnergy

/-! # The uniform two-square-root variance bound for the actual profile matrix -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profileCreation_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M : ℝ} (hM : 0 ≤ M) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (b : Bool) :
    ‖taggedCreationSum b (circularProfileCoefficient S b)‖ ≤ Real.sqrt M := by
  let d : ι → ℝ := fun i => if b then ∑ j, S i j else ∑ j, S j i
  apply taggedCreationSum_norm_le_sqrt b _ d hM
  · intro i
    cases b <;> exact Finset.sum_nonneg (fun j _ => hS _ _)
  · intro i
    cases b
    · exact hCols i
    · exact hRows i
  · have h := circularProfileCoefficient_energy S hS b
    cases b <;> simpa only [d, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_sum] using h

theorem profileStarWordOperator_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M : ℝ} (hM : 0 ≤ M) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (a : ι → ℂ) :
    ‖profileStarWordOperator S a (.circular false)‖ ≤ 2 * Real.sqrt M := by
  rw [profileStarWordOperator_creation_split]
  calc
    _ ≤ ‖taggedCreationSum false (circularProfileCoefficient S false)‖ +
        ‖star (taggedCreationSum true (circularProfileCoefficient S true))‖ := norm_add_le _ _
    _ = ‖taggedCreationSum false (circularProfileCoefficient S false)‖ +
        ‖taggedCreationSum true (circularProfileCoefficient S true)‖ := by
          have h1 := CStarRing.norm_star_mul_self
            (x := star (taggedCreationSum true (circularProfileCoefficient S true)))
          have h2 := CStarRing.norm_self_mul_star
            (x := taggedCreationSum true (circularProfileCoefficient S true))
          rw [star_star] at h1
          have hNorm : ‖star (taggedCreationSum true (circularProfileCoefficient S true))‖ =
              ‖taggedCreationSum true (circularProfileCoefficient S true)‖ := by
            nlinarith [norm_nonneg (taggedCreationSum true (circularProfileCoefficient S true)),
              norm_nonneg (star (taggedCreationSum true (circularProfileCoefficient S true)))]
          rw [hNorm]
    _ ≤ Real.sqrt M + Real.sqrt M := add_le_add
      (profileCreation_norm_bound S hS hM hRows hCols false)
      (profileCreation_norm_bound S hS hM hRows hCols true)
    _ = _ := by ring

variable [Nonempty ι]

theorem fockProfileOperatorEmbedding_injective :
    Function.Injective (fockProfileOperatorEmbedding (ι := ι)) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply Subtype.val_injective
  exact congrArg (fun Z : FockOperatorMatrix ι ((ι × ι) × Bool) => Z i j) h

theorem fockProfileOperatorEmbedding_norm (X : FockProfileMatrixAlgebra ι) :
    ‖fockProfileOperatorEmbedding X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map _ fockProfileOperatorEmbedding_injective X

theorem fockProfileMatrix_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M : ℝ} (hM : 0 ≤ M) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) : ‖fockProfileMatrix S‖ ≤ 2 * Real.sqrt M := by
  rw [← fockProfileOperatorEmbedding_norm,
    ← profileStarWordOperator_circular_embedding S (fun _ => 0)]
  exact profileStarWordOperator_norm_bound S hS hM hRows hCols _

theorem fockDiagonalMatrix_norm_bound (a : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, ‖a i‖ ≤ A) : ‖fockDiagonalMatrix a‖ ≤ A := by
  apply cstarDiagonal_norm_le _ hA
  intro i
  simpa only [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one] using ha i

end EllipticLaw.Section5
