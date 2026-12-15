module

public import EllipticLaw.Section4.FockTomitaOperator
public import EllipticLaw.Section4.FockPolynomialVacuumBasis

/-! # The antiunitary sends polynomial vacuum vectors to adjoint vacuum vectors -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {κ : Type*} [DecidableEq κ]

def fockRightCircularPolynomialAlgebra (κ : Type*) [DecidableEq κ] :
    StarSubalgebra ℂ (CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :=
  StarAlgebra.adjoin ℂ (Set.range (fockRightCircular (κ := κ)))

theorem fockTomitaConjugate_mem_rightPolynomial
    {P : CircularFockSpace κ →L[ℂ] CircularFockSpace κ} (hP : P ∈ fockCircularPolynomialAlgebra κ) :
    fockTomitaConjugate P ∈ fockRightCircularPolynomialAlgebra κ := by
  change P ∈ StarAlgebra.adjoin ℂ (Set.range (fockCircular (κ := κ))) at hP
  induction hP using StarAlgebra.adjoin_induction with
  | mem P hP =>
    rcases hP with ⟨k,rfl⟩
    rw [fockTomitaConjugate_circular, ← ContinuousLinearMap.star_eq_adjoint]
    exact star_mem (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self k))
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, fockTomitaConjugate_smul, fockTomitaConjugate_one]
    exact (fockRightCircularPolynomialAlgebra κ).smul_mem (one_mem _) (star c)
  | add P Q hP hQ ihP ihQ =>
    rw [fockTomitaConjugate_add]
    exact add_mem ihP ihQ
  | mul P Q hP hQ ihP ihQ =>
    rw [fockTomitaConjugate_mul]
    exact mul_mem ihP ihQ
  | star P hP ihP =>
    rw [fockTomitaConjugate_star]
    exact star_mem ihP

theorem fockRightPolynomial_commute_of_rightCentralizer
    {T R : CircularFockSpace κ →L[ℂ] CircularFockSpace κ}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (Set.range (fockRightCircular (κ := κ))))
    (hR : R ∈ fockRightCircularPolynomialAlgebra κ) : Commute T R := by
  have hR' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ
    (Set.range (fockRightCircular (κ := κ))) hR
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hR' T hT).1

theorem fockTomita_polynomial_vacuum
    {P : CircularFockSpace κ →L[ℂ] CircularFockSpace κ} (hP : P ∈ fockCircularPolynomialAlgebra κ) :
    fockTomita (P fockVacuum) = star P fockVacuum := by
  change P ∈ StarAlgebra.adjoin ℂ (Set.range (fockCircular (κ := κ))) at hP
  induction hP using StarAlgebra.adjoin_induction with
  | mem P hP =>
    rcases hP with ⟨k,rfl⟩
    have h := congrArg (fun T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => T fockVacuum)
      (fockTomitaConjugate_circular k)
    rw [fockTomitaConjugate_vacuum, fockRightCircular_adjoint_vacuum] at h
    exact h
  | algebraMap c =>
    simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      map_smulₛₗ, fockTomita_vacuum, star_smul]
  | add P Q hP hQ ihP ihQ =>
    simp only [ContinuousLinearMap.add_apply, map_add, star_add, ihP, ihQ]
  | mul P Q hP hQ ihP ihQ =>
    have hComm := fockRightPolynomial_commute_of_rightCentralizer
      (fockCircularPolynomialAlgebra_le_rightCentralizer (star_mem hQ))
      (fockTomitaConjugate_mem_rightPolynomial hP)
    calc
      fockTomita ((P * Q) fockVacuum) = fockTomitaConjugate P (fockTomita (Q fockVacuum)) := by
        rw [fockTomitaConjugate_apply, fockTomita_involutive]
        rfl
      _ = fockTomitaConjugate P (star Q fockVacuum) := by rw [ihQ]
      _ = star Q (fockTomitaConjugate P fockVacuum) := by
        exact (congrArg (fun T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => T fockVacuum) hComm.eq).symm
      _ = star Q (star P fockVacuum) := by rw [fockTomitaConjugate_vacuum, ihP]
      _ = star (P * Q) fockVacuum := by rw [star_mul]; rfl
  | star P hP ihP =>
    have h := congrArg fockTomita ihP
    rw [fockTomita_involutive] at h
    simpa only [star_star] using h.symm

end EllipticLaw.Section4
