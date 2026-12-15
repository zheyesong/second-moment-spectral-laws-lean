module

public import EllipticLaw.Section4.FockCreation

/-! # The concrete vacuum state on word Fock-space operators -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]

def fockVacuumState : (WordFockSpace α →L[ℂ] WordFockSpace α) →L[ℂ] ℂ :=
  (innerSL ℂ (fockVacuum (α := α))).comp
    (ContinuousLinearMap.apply ℂ (WordFockSpace α) (fockVacuum (α := α)))

theorem fockVacuumState_inner (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumState T = inner ℂ fockVacuum (T fockVacuum) := rfl

theorem fockVacuumState_coordinate (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumState T = T fockVacuum [] := inner_fockBasis [] _

theorem fockVacuumState_one :
    fockVacuumState (1 : WordFockSpace α →L[ℂ] WordFockSpace α) = 1 := by
  rw [fockVacuumState_inner]
  simp [inner_self_eq_norm_sq_to_K, fockVacuum_norm]

theorem fockVacuumState_norm_bound (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    ‖fockVacuumState T‖ ≤ ‖T‖ := by
  rw [fockVacuumState_inner]
  calc
    _ ≤ ‖fockVacuum (α := α)‖ * ‖T fockVacuum‖ := norm_inner_le_norm _ _
    _ ≤ ‖fockVacuum (α := α)‖ * (‖T‖ * ‖fockVacuum‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [fockVacuum_norm]; ring

theorem fockVacuumState_adjoint (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumState (ContinuousLinearMap.adjoint T) = star (fockVacuumState T) := by
  rw [fockVacuumState_inner, fockVacuumState_inner,
    ContinuousLinearMap.adjoint_inner_right]
  simpa only [Complex.star_def] using (inner_conj_symm (𝕜 := ℂ) (T fockVacuum) fockVacuum).symm

theorem fockVacuumState_adjoint_mul (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    fockVacuumState ((ContinuousLinearMap.adjoint T).comp T) = (‖T fockVacuum‖ ^ 2 : ℝ) := by
  rw [fockVacuumState_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem fockVacuumState_adjoint_mul_re_nonneg (T : WordFockSpace α →L[ℂ] WordFockSpace α) :
    0 ≤ (fockVacuumState ((ContinuousLinearMap.adjoint T).comp T)).re := by
  rw [fockVacuumState_adjoint_mul]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg ‖T fockVacuum‖

theorem fockCreation_vacuum_expectation (a : α) : fockVacuumState (fockCreation a) = 0 := by
  rw [fockVacuumState_coordinate]
  unfold fockVacuum
  rw [fockCreation_basis]
  simp [fockBasis, lp.single_apply_ne]

theorem fockAnnihilation_vacuum_expectation (a : α) :
    fockVacuumState (ContinuousLinearMap.adjoint (fockCreation a)) = 0 := by
  rw [fockVacuumState_adjoint, fockCreation_vacuum_expectation, star_zero]

end EllipticLaw.Section4
