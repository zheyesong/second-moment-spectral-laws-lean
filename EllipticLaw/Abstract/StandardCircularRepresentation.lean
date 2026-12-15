module

public import EllipticLaw.Abstract.CircularProfilePolynomial
public import EllipticLaw.Abstract.BrownLawTransfer

/-! # Circular joint laws give the same profile trace-log and Brown measure in every representation

The hypothesis here is the entire independently defined circular Wick joint law.
The equivalence of that law with centered-subalgebra freeness is a separate task.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {κ A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem circularStarWord_map (f : A →⋆ₐ[ℂ] B) (c : κ → A) (W : List (κ × Bool)) :
    f (circularStarWord c W) = circularStarWord (fun k => f (c k)) W := by
  induction W with
  | nil => simp [circularStarWord]
  | cons a W ih =>
    change f ((if a.2 then star (c a.1) else c a.1) * circularStarWord c W) =
      (if a.2 then star (f (c a.1)) else f (c a.1)) * circularStarWord (fun k => f (c k)) W
    rw [map_mul, ih]
    rcases a with ⟨k, b⟩
    cases b <;> simp [map_star]

theorem fockCStar_standard_joint_law [DecidableEq κ] :
    HasStandardCircularJointLaw (fockCircularCStarState κ) (fockCircularGenerator (κ := κ)) := by
  intro W
  have h := fockVonNeumannCircular_standard_joint_law (κ := κ) W
  have hTrace (T : fockCircularCStarAlgebra κ) :
      fockCircularVonNeumannState κ (fockCircularCStarToVonNeumann κ T) = fockCircularCStarState κ T := rfl
  rw [← hTrace, circularStarWord_map]
  exact h

variable [PartialOrder A] [StarOrderedRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem circularProfile_sameStarMoments (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (a : ι → ℂ) :
    SameStarMoments (matrixTraceState φ) fockNormalizedMatrixTrace
      (deformedProfileMatrix S a c) (fockDeformedMatrix S a) := by
  have hJoint := sameJointStarMoments_of_standard (A := A) (B := FockProfileAlgebra ι)
    φ (fockCircularCStarState (ι × ι)) c (fockCircularGenerator (κ := ι × ι))
    hCircular fockCStar_standard_joint_law
  have h := matrixPolynomial_sameStarMoments (A := A) (B := FockProfileAlgebra ι)
    φ (fockCircularCStarState (ι × ι)) c (fockCircularGenerator (κ := ι × ι)) hJoint
    (profileMatrixWordPolynomial S a)
  simpa only [profileMatrixWordPolynomial_eval, deformedProfileMatrix_fock, fockNormalizedMatrixTrace] using h

theorem circularProfile_regularizedLogPotential_eq (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    regularizedLogPotential (matrixTraceState φ) (deformedProfileMatrix S a c) η z =
      fockRegularizedLogPotential S a η z := by
  letI := standardCircularJointLaw_nontrivial φ c hCircular
  exact regularizedLogPotential_eq (A := CStarMatrix ι ι A) (B := FockProfileMatrixAlgebra ι)
    (matrixTraceState φ) fockNormalizedMatrixTrace _ _
    (circularProfile_sameStarMoments φ c hCircular S a) hη z

theorem circularProfile_isBrownLaw (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) (fockBrownMeasure S hS a) := by
  letI := standardCircularJointLaw_nontrivial φ c hCircular
  exact (isBrownLaw_iff_of_sameStarMoments (A := CStarMatrix ι ι A) (B := FockProfileMatrixAlgebra ι)
    (matrixTraceState φ) fockNormalizedMatrixTrace _ _
    (circularProfile_sameStarMoments φ c hCircular S a) (fockBrownMeasure S hS a)).mpr
      (fockBrownMeasure_isBrownLaw S hS a)

theorem circularProfile_brownLaw_unique (φ : A →L[ℂ] ℂ) (c : ι × ι → A)
    (hCircular : HasStandardCircularJointLaw φ c) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (ν : MeasureTheory.ProbabilityMeasure ℂ)
    (hν : IsBrownLaw (matrixTraceState φ) (deformedProfileMatrix S a c) ν) : ν = fockBrownMeasure S hS a := by
  letI := standardCircularJointLaw_nontrivial φ c hCircular
  exact hν.unique (circularProfile_isBrownLaw φ c hCircular S hS a)

end EllipticLaw.Abstract
