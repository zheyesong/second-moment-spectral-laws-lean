module

public import EllipticLaw.Section4.FockCircularTrace
public import Mathlib.Data.List.Basic

/-! # The vacuum separates the commutant of the right circular operators -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

theorem fockRightCreation_basis {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    fockRightCreation a (fockBasis w) = fockBasis (w ++ [a]) :=
  fockRightCreation_single a w 1

theorem fockRightCircular_basis (k : κ) (w : List (κ × Bool)) :
    fockRightCircular k (fockBasis w) = fockBasis (w ++ [(k,false)]) +
      ContinuousLinearMap.adjoint (fockRightCreation (k,true)) (fockBasis w) := by
  rw [fockRightCircular, ContinuousLinearMap.add_apply, fockRightCreation_basis]

theorem fockRightCircular_adjoint_basis (k : κ) (w : List (κ × Bool)) :
    ContinuousLinearMap.adjoint (fockRightCircular k) (fockBasis w) = fockBasis (w ++ [(k,true)]) +
      ContinuousLinearMap.adjoint (fockRightCreation (k,false)) (fockBasis w) := by
  rw [fockRightCircular, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.adjoint_adjoint, fockRightCreation_basis, add_comm]

/-- This proves the separating property directly by word-length induction. -/
theorem fock_rightCircular_vacuum_separating
    (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (hComm : ∀ k, Commute T (fockRightCircular k))
    (hCommStar : ∀ k, Commute T (ContinuousLinearMap.adjoint (fockRightCircular k)))
    (hZero : T fockVacuum = 0) : T = 0 := by
  have hKill : ∀ n : ℕ, ∀ w : List (κ × Bool), w.length = n → T (fockBasis w) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn
      rcases List.eq_nil_or_concat' w with hw | ⟨v, ⟨k,b⟩, rfl⟩
      · subst w
        exact hZero
      · have hvLen : v.length < n := by simp only [List.length_append, List.length_singleton] at hn; omega
        have hv : T (fockBasis v) = 0 := ih v.length hvLen v rfl
        have hAnn (a : κ × Bool) :
            T (ContinuousLinearMap.adjoint (fockRightCreation a) (fockBasis v)) = 0 := by
          rcases List.eq_nil_or_concat' v with hv0 | ⟨u, c, rfl⟩
          · subst v
            rw [show fockBasis ([] : List (κ × Bool)) = fockVacuum from rfl,
              fockRightAnnihilation_vacuum, map_zero]
          · have huLen : u.length < n := by
              simp only [List.length_append, List.length_singleton] at hvLen
              omega
            change T (ContinuousLinearMap.adjoint (fockRightCreation a) (lp.single 2 (u ++ [c]) 1)) = 0
            rw [fockRightAnnihilation_single]
            by_cases hac : a = c
            · rw [if_pos hac]
              exact ih u.length huLen u rfl
            · rw [if_neg hac, map_zero]
        cases b with
        | false =>
          have h := congrArg (fun U : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => U (fockBasis v)) (hComm k).eq
          change T (fockRightCircular k (fockBasis v)) = fockRightCircular k (T (fockBasis v)) at h
          rw [fockRightCircular_basis, map_add, hAnn, hv, map_zero, add_zero] at h
          exact h
        | true =>
          have h := congrArg (fun U : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => U (fockBasis v)) (hCommStar k).eq
          change T (ContinuousLinearMap.adjoint (fockRightCircular k) (fockBasis v)) =
            ContinuousLinearMap.adjoint (fockRightCircular k) (T (fockBasis v)) at h
          rw [fockRightCircular_adjoint_basis, map_add, hAnn, hv, map_zero, add_zero] at h
          exact h
  apply fockOperator_ext_basis
  intro w
  simpa only [ContinuousLinearMap.zero_apply] using hKill w.length w rfl

theorem fockCircularCStarAlgebra_le_rightCentralizer :
    fockCircularCStarAlgebra κ ≤ StarSubalgebra.centralizer ℂ (Set.range (fockRightCircular (κ := κ))) := by
  apply StarSubalgebra.topologicalClosure_minimal fockCircularPolynomialAlgebra_le_rightCentralizer
  exact Set.isClosed_centralizer _

theorem fockCircularCStar_vacuum_separating (T : fockCircularCStarAlgebra κ)
    (hZero : (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) fockVacuum = 0) : T = 0 := by
  have hC := (StarSubalgebra.mem_centralizer_iff ℂ).mp (fockCircularCStarAlgebra_le_rightCentralizer T.property)
  have hT := fock_rightCircular_vacuum_separating (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)
    (fun k => ((hC _ (Set.mem_range_self k)).1.symm))
    (fun k => by
      change (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) * ContinuousLinearMap.adjoint (fockRightCircular k) = _
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (hC _ (Set.mem_range_self k)).2.symm) hZero
  exact Subtype.ext hT

/-- The state on the constructed C-star algebra is faithful. -/
theorem fockCircularCStarState_faithful (T : fockCircularCStarAlgebra κ)
    (hZero : fockCircularCStarState κ (star T * T) = 0) : T = 0 := by
  apply fockCircularCStar_vacuum_separating T
  change fockVacuumState ((ContinuousLinearMap.adjoint (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)).comp (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ)) = 0 at hZero
  rw [fockVacuumState_adjoint_mul] at hZero
  have hNorm : ‖(T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) fockVacuum‖ ^ 2 = 0 := by exact_mod_cast hZero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm)

end EllipticLaw.Section4
