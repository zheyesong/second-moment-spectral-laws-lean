module

public import EllipticLaw.Section4.FockTomitaConjugation

/-! # Conjugating actual operators by the explicit Fock antiunitary -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {κ : Type*} [DecidableEq κ]

def fockTomitaConjugate (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    CircularFockSpace κ →L[ℂ] CircularFockSpace κ :=
  fockTomita.comp (T.comp fockTomita)

theorem fockTomitaConjugate_apply (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) (ξ : CircularFockSpace κ) :
    fockTomitaConjugate T ξ = fockTomita (T (fockTomita ξ)) := rfl

theorem fockTomitaConjugate_one : fockTomitaConjugate (1 : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact fockTomita_involutive ξ

theorem fockTomitaConjugate_add (S T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockTomitaConjugate (S + T) = fockTomitaConjugate S + fockTomitaConjugate T := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact map_add fockTomita (S (fockTomita ξ)) (T (fockTomita ξ))

theorem fockTomitaConjugate_mul (S T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockTomitaConjugate (S * T) = fockTomitaConjugate S * fockTomitaConjugate T := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [fockTomitaConjugate_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, fockTomita_involutive (T (fockTomita ξ))]

theorem fockTomitaConjugate_smul (c : ℂ) (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockTomitaConjugate (c • T) = star c • fockTomitaConjugate T := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact fockTomita.map_smulₛₗ c (T (fockTomita ξ))

theorem fockTomitaConjugate_star (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockTomitaConjugate (star T) = star (fockTomitaConjugate T) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro ξ ψ
  change inner ℂ (fockTomita (star T (fockTomita ξ))) ψ =
    inner ℂ ξ (fockTomita (T (fockTomita ψ)))
  calc
    _ = inner ℂ (fockTomita (star T (fockTomita ξ))) (fockTomita (fockTomita ψ)) := by
      rw [fockTomita_involutive]
    _ = star (inner ℂ (star T (fockTomita ξ)) (fockTomita ψ)) := fockTomita_inner _ _
    _ = star (inner ℂ (fockTomita ξ) (T (fockTomita ψ))) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by rw [← fockTomita_inner, fockTomita_involutive]

theorem fockTomitaWord_cons (a : κ × Bool) (w : List (κ × Bool)) :
    fockTomitaWord (a :: w) = fockTomitaWord w ++ [flipFockLetter a] := by
  simp [fockTomitaWord]

theorem fockTomitaConjugate_creation (a : κ × Bool) :
    fockTomitaConjugate (fockCreation a) = fockRightCreation (flipFockLetter a) := by
  apply fockOperator_ext_single
  intro w c
  change fockTomita (fockCreation a (fockTomita (lp.single 2 w c))) = _
  rw [fockTomita_single, fockCreation_single, fockTomita_single, fockTomitaWord_cons,
    fockTomitaWord_involutive w, star_star, fockRightCreation_single]

theorem fockTomitaConjugate_circular (k : κ) :
    fockTomitaConjugate (fockCircular k) = ContinuousLinearMap.adjoint (fockRightCircular k) := by
  rw [fockCircular, fockTomitaConjugate_add, fockTomitaConjugate_creation]
  rw [← ContinuousLinearMap.star_eq_adjoint, fockTomitaConjugate_star,
    fockTomitaConjugate_creation, ContinuousLinearMap.star_eq_adjoint]
  simp only [flipFockLetter, Bool.not_false, Bool.not_true, fockRightCircular, map_add,
    ContinuousLinearMap.adjoint_adjoint]
  exact add_comm _ _

theorem fockTomitaConjugate_vacuum (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) :
    fockTomitaConjugate T fockVacuum = fockTomita (T fockVacuum) := by
  rw [fockTomitaConjugate_apply, fockTomita_vacuum]

end EllipticLaw.Section4
