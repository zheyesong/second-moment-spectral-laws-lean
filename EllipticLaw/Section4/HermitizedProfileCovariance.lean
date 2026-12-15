module

public import EllipticLaw.Basic

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sparse Hermitized creation coefficients and their exact self-energy map -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev HermitizedSite (ι : Type*) := Sum ι ι

def hermitizedCreationCoefficient (S : Profile ι) (e : (ι × ι) × Bool) :
    Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  if e.2 then Matrix.single (Sum.inr e.1.2) (Sum.inl e.1.1) (Real.sqrt (S e.1.1 e.1.2))
    else Matrix.single (Sum.inl e.1.1) (Sum.inr e.1.2) (Real.sqrt (S e.1.1 e.1.2))

def hermitizedProfileSelfEnergy (S : Profile ι)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun i => ∑ j, (S i j : ℂ) * M (Sum.inr j) (Sum.inr j))
    (fun j => ∑ i, (S i j : ℂ) * M (Sum.inl i) (Sum.inl i)))

theorem single_sqrt_covariance {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (i j : J) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.single i j (Real.sqrt s : ℂ) * M * (Matrix.single i j (Real.sqrt s : ℂ)).conjTranspose =
      Matrix.single i i ((s : ℂ) * M j j) := by
  rw [Matrix.conjTranspose_single, Matrix.single_mul_mul_single]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt s : ℂ)^2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs
  congr 1
  calc
    _ = (Real.sqrt s : ℂ)^2 * M j j := by ring
    _ = _ := by rw [hsq]

/-- The covariance map has exactly the row and transpose-row form in (4.10). -/
theorem hermitizedCreationCoefficient_selfEnergy (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) :
    (∑ e : (ι × ι) × Bool, hermitizedCreationCoefficient S e * M * (hermitizedCreationCoefficient S e).conjTranspose) =
      hermitizedProfileSelfEnergy S M := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hermitizedCreationCoefficient, Bool.false_eq_true, if_false, if_true]
  have hTerms : (∑ i, ∑ j,
      (Matrix.single (Sum.inr j) (Sum.inl i) (Real.sqrt (S i j) : ℂ) * M *
        (Matrix.single (Sum.inr j) (Sum.inl i) (Real.sqrt (S i j) : ℂ)).conjTranspose +
      Matrix.single (Sum.inl i) (Sum.inr j) (Real.sqrt (S i j) : ℂ) * M *
        (Matrix.single (Sum.inl i) (Sum.inr j) (Real.sqrt (S i j) : ℂ)).conjTranspose)) =
      ∑ i, ∑ j,
        (Matrix.single (Sum.inr j) (Sum.inr j) ((S i j : ℂ) * M (Sum.inl i) (Sum.inl i)) +
        Matrix.single (Sum.inl i) (Sum.inl i) ((S i j : ℂ) * M (Sum.inr j) (Sum.inr j))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [single_sqrt_covariance M _ _ (hS i j), single_sqrt_covariance M _ _ (hS i j)]
  rw [hTerms]
  ext u v
  simp only [Matrix.sum_apply, Matrix.add_apply]
  cases u <;> cases v <;>
    simp [hermitizedProfileSelfEnergy, Matrix.diagonal_apply, Matrix.single_apply, ite_and, eq_comm]

end EllipticLaw.Section4
