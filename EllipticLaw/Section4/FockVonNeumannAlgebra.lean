module

public import EllipticLaw.Section4.FockCircularSeparating
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # A concrete von Neumann algebra containing the circular Fock model

This is the commutant of the right circular family and its adjoints. Its
bicommutant identity, inclusion of the constructed C-star algebra, normalized
positive vacuum state and faithfulness are proved directly. Traciality on this
larger algebra is a subsequent obligation.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (κ : Type*) [DecidableEq κ]

def fockCircularVonNeumannAlgebra : VonNeumannAlgebra (CircularFockSpace κ) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range (fockRightCircular (κ := κ)))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer
      (Set.range (fockRightCircular (κ := κ)) ∪ star (Set.range (fockRightCircular (κ := κ)))))) =
        Set.centralizer (Set.range (fockRightCircular (κ := κ)) ∪ star (Set.range (fockRightCircular (κ := κ))))
    exact Set.centralizer_centralizer_centralizer _

instance fockCircularVonNeumannAlgebra_isClosed :
    IsClosed ((fockCircularVonNeumannAlgebra κ).toStarSubalgebra :
      Set (CircularFockSpace κ →L[ℂ] CircularFockSpace κ)) := by
  change IsClosed (Set.centralizer (Set.range (fockRightCircular (κ := κ)) ∪
    star (Set.range (fockRightCircular (κ := κ)))))
  exact Set.isClosed_centralizer _

def fockCircularVonNeumannState : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra →L[ℂ] ℂ :=
  fockVacuumState.comp (fockCircularVonNeumannAlgebra κ).toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL

theorem fockCircularVonNeumannState_one : fockCircularVonNeumannState κ 1 = 1 := fockVacuumState_one

theorem fockCircularCStar_le_vonNeumann :
    fockCircularCStarAlgebra κ ≤ (fockCircularVonNeumannAlgebra κ).toStarSubalgebra :=
  fockCircularCStarAlgebra_le_rightCentralizer

def fockCircularCStarToVonNeumann : fockCircularCStarAlgebra κ →⋆ₐ[ℂ]
    (fockCircularVonNeumannAlgebra κ).toStarSubalgebra :=
  StarSubalgebra.inclusion (fockCircularCStar_le_vonNeumann κ)

theorem fockCircularVonNeumannState_restrict (T : fockCircularCStarAlgebra κ) :
    fockCircularVonNeumannState κ (fockCircularCStarToVonNeumann κ T) = fockCircularCStarState κ T := rfl

theorem fockCircularVonNeumannState_star_mul_nonneg
    (T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra) :
    0 ≤ (fockCircularVonNeumannState κ (star T * T)).re :=
  fockVacuumState_adjoint_mul_re_nonneg (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)

theorem fockCircularVonNeumann_vacuum_separating
    (T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra)
    (hZero : (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) fockVacuum = 0) : T = 0 := by
  have hC := (StarSubalgebra.mem_centralizer_iff ℂ).mp T.property
  apply Subtype.ext
  exact fock_rightCircular_vacuum_separating (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (fun k => (hC _ (Set.mem_range_self k)).1.symm)
    (fun k => by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (hC _ (Set.mem_range_self k)).2.symm) hZero

theorem fockCircularVonNeumannState_faithful
    (T : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra)
    (hZero : fockCircularVonNeumannState κ (star T * T) = 0) : T = 0 := by
  apply fockCircularVonNeumann_vacuum_separating κ T
  change fockVacuumState ((ContinuousLinearMap.adjoint
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)).comp
      (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)) = 0 at hZero
  rw [fockVacuumState_adjoint_mul] at hZero
  have hNorm : ‖(T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) fockVacuum‖ ^ 2 = 0 := by exact_mod_cast hZero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm)

end EllipticLaw.Section4
