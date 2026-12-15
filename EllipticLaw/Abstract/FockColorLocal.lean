module

public import EllipticLaw.Abstract.FockWordSuffix
public import EllipticLaw.Abstract.WordPolynomialAlgebra

/-! # Monochromatic operators act identically before every foreign suffix -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {κ : Type*} [DecidableEq κ]

def FockColorLocal (i : κ) (T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) : Prop :=
  (∀ ξ ∈ fockColorWordSpace i, T ξ ∈ fockColorWordSpace i) ∧
  ∀ w, ForeignSuffix i w → ∀ ξ ∈ fockColorWordSpace i,
    T (fockWordSuffix w ξ) = fockWordSuffix w (T ξ)

theorem fockColorLocal_zero (i : κ) : FockColorLocal i 0 := by
  constructor
  · intro ξ hξ; exact (fockColorWordSpace i).zero_mem
  · intro w hw ξ hξ; simp

theorem fockColorLocal_one (i : κ) : FockColorLocal i 1 := by
  exact ⟨fun ξ hξ => hξ, fun _ _ _ _ => rfl⟩

theorem FockColorLocal.add {i : κ} {S T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ}
    (hS : FockColorLocal i S) (hT : FockColorLocal i T) : FockColorLocal i (S + T) := by
  constructor
  · intro ξ hξ; exact (fockColorWordSpace i).add_mem (hS.1 ξ hξ) (hT.1 ξ hξ)
  · intro w hw ξ hξ
    simp only [ContinuousLinearMap.add_apply, hS.2 w hw ξ hξ, hT.2 w hw ξ hξ, map_add]

theorem FockColorLocal.smul {i : κ} {T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ}
    (hT : FockColorLocal i T) (t : ℂ) : FockColorLocal i (t • T) := by
  constructor
  · intro ξ hξ; exact (fockColorWordSpace i).smul_mem t (hT.1 ξ hξ)
  · intro w hw ξ hξ
    simp only [ContinuousLinearMap.smul_apply, hT.2 w hw ξ hξ, map_smul]

theorem FockColorLocal.mul {i : κ} {S T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ}
    (hS : FockColorLocal i S) (hT : FockColorLocal i T) : FockColorLocal i (S * T) := by
  constructor
  · intro ξ hξ; exact hS.1 _ (hT.1 ξ hξ)
  · intro w hw ξ hξ
    change S (T (fockWordSuffix w ξ)) = fockWordSuffix w (S (T ξ))
    rw [hT.2 w hw ξ hξ, hS.2 w hw (T ξ) (hT.1 ξ hξ)]

theorem fockColorLocal_creation (i : κ) (a : κ × Bool) (ha : a.1 = i) :
    FockColorLocal i (fockCreation a) := by
  refine ⟨fockCreation_colorWordSpace i a ha, ?_⟩
  intro w hw ξ hξ
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact fockCreation_suffix_basis a v w
  | zero => simp
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul t x hx ih => simp only [map_smul, ih]

theorem fockColorLocal_annihilation (i : κ) (a : κ × Bool) (ha : a.1 = i) :
    FockColorLocal i (ContinuousLinearMap.adjoint (fockCreation a)) := by
  refine ⟨fockAnnihilation_colorWordSpace i a, ?_⟩
  intro w hw ξ hξ
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact fockAnnihilation_suffix_basis i a ha v w hw
  | zero => simp
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul t x hx ih => simp only [map_smul, ih]

theorem fockColorLocal_circular (i : κ) : FockColorLocal i (fockCircular i) :=
  (fockColorLocal_creation i (i, false) rfl).add
    (fockColorLocal_annihilation i (i, true) rfl)

theorem fockColorLocal_circular_star (i : κ) : FockColorLocal i (star (fockCircular i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, fockCircular, map_add,
    ContinuousLinearMap.adjoint_adjoint]
  exact (fockColorLocal_annihilation i (i, false) rfl).add
    (fockColorLocal_creation i (i, true) rfl)

theorem fockColorLocal_word (i : κ) (W : List Bool) :
    FockColorLocal i (wordEval (fun b => if b then star (fockCircular i) else fockCircular i) W) := by
  induction W with
  | nil => exact fockColorLocal_one i
  | cons b W ih =>
    apply FockColorLocal.mul _ ih
    cases b
    · exact fockColorLocal_circular i
    · exact fockColorLocal_circular_star i

theorem fockColorLocal_polynomial (i : κ) (P : WordPolynomial Bool) :
    FockColorLocal i (wordPolynomialEval
      (fun b => if b then star (fockCircular i) else fockCircular i) P) := by
  induction P with
  | nil => exact fockColorLocal_zero i
  | cons p P ih => exact ((fockColorLocal_word i p.2).smul p.1).add ih

end EllipticLaw.Abstract
