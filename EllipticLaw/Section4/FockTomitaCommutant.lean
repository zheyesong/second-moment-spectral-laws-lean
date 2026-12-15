module

public import EllipticLaw.Section4.FockTomitaPolynomial
public import EllipticLaw.Section4.FockVonNeumannAlgebra

/-! # The explicit Tomita identity on the full right circular commutant -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {κ : Type*} [DecidableEq κ]

theorem fockTomita_rightCentralizer_adjoint_vacuum
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range (fockRightCircular (κ := κ)))) :
    fockTomita (T fockVacuum) = star T fockVacuum := by
  apply fockPolynomialVacuum_inner_ext
  intro P hP
  let R := fockTomitaConjugate (star P)
  have hR : R ∈ fockRightCircularPolynomialAlgebra κ := fockTomitaConjugate_mem_rightPolynomial (star_mem hP)
  have hTR : Commute T R := fockRightPolynomial_commute_of_rightCentralizer hT hR
  have hRv : R fockVacuum = P fockVacuum := by
    dsimp only [R]
    rw [fockTomitaConjugate_vacuum, fockTomita_polynomial_vacuum (star_mem hP), star_star]
  have hRstarv : star R fockVacuum = star P fockVacuum := by
    dsimp only [R]
    rw [← fockTomitaConjugate_star, star_star, fockTomitaConjugate_vacuum,
      fockTomita_polynomial_vacuum hP]
  have hTRv : T (R fockVacuum) = R (T fockVacuum) :=
    congrArg (fun U : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => U fockVacuum) hTR.eq
  calc
    inner ℂ (P fockVacuum) (fockTomita (T fockVacuum)) =
        inner ℂ (T fockVacuum) (fockTomita (P fockVacuum)) := fockTomita_inner_swap _ _
    _ = inner ℂ (T fockVacuum) (star P fockVacuum) := by rw [fockTomita_polynomial_vacuum hP]
    _ = inner ℂ (T fockVacuum) (star R fockVacuum) := by rw [hRstarv]
    _ = inner ℂ (R (T fockVacuum)) fockVacuum := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (T (R fockVacuum)) fockVacuum := by rw [hTRv]
    _ = inner ℂ (T (P fockVacuum)) fockVacuum := by rw [hRv]
    _ = inner ℂ (P fockVacuum) (star T fockVacuum) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem fock_rightCentralizer_vacuum_norm_adjoint
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range (fockRightCircular (κ := κ)))) :
    ‖star T fockVacuum‖ = ‖T fockVacuum‖ := by
  rw [← fockTomita_rightCentralizer_adjoint_vacuum T hT, fockTomita_norm]

theorem fockCircularVonNeumannState_star_mul_eq_mul_star
    (T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra) :
    fockCircularVonNeumannState κ (star T * T) = fockCircularVonNeumannState κ (T * star T) := by
  let U : CircularFockSpace κ →L[ℂ] CircularFockSpace κ := T
  change fockVacuumState ((ContinuousLinearMap.adjoint U).comp U) =
    fockVacuumState (U.comp (ContinuousLinearMap.adjoint U))
  have h := fockVacuumState_adjoint_mul (ContinuousLinearMap.adjoint U)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  rw [fockVacuumState_adjoint_mul, h]
  have hNorm := fock_rightCentralizer_vacuum_norm_adjoint U T.property
  rw [ContinuousLinearMap.star_eq_adjoint] at hNorm
  rw [hNorm]

end EllipticLaw.Section4
