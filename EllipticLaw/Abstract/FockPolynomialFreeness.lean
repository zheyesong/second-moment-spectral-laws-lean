module

public import EllipticLaw.Abstract.FockCenteredColorSpace
public import EllipticLaw.Abstract.Freeness
public import EllipticLaw.Section4.FockCircularTrace

/-! # Centered-alternating freeness proved for the concrete Fock family -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {κ : Type*} [DecidableEq κ]

def fockColorLocalAlgebra (i : κ) : Subalgebra ℂ (CircularFockSpace κ →L[ℂ] CircularFockSpace κ) where
  carrier := {T | FockColorLocal i T}
  zero_mem' := fockColorLocal_zero i
  one_mem' := fockColorLocal_one i
  add_mem' := FockColorLocal.add
  mul_mem' := FockColorLocal.mul
  algebraMap_mem' t := by
    change FockColorLocal i (algebraMap ℂ _ t)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (fockColorLocal_one i).smul t

theorem alternating_fockColorLocal_product_head
    (a : κ × (CircularFockSpace κ →L[ℂ] CircularFockSpace κ))
    (L : List (κ × (CircularFockSpace κ →L[ℂ] CircularFockSpace κ)))
    (hAlt : (a :: L).IsChain (fun x y => x.1 ≠ y.1))
    (hLocal : ∀ b ∈ a :: L, FockColorLocal b.1 b.2)
    (hZero : ∀ b ∈ a :: L, fockVacuumState b.2 = 0) :
    ((a :: L).map Prod.snd).prod fockVacuum ∈ fockHeadColorSpace a.1 := by
  induction L generalizing a with
  | nil =>
    simpa using fockNonemptyColorSpace_le_head a.1
      (centered_fockColorLocal_vacuum a.1 a.2 (hLocal a (by simp)) (hZero a (by simp)))
  | cons b L ih =>
    have hAlt' := List.isChain_cons_cons.mp hAlt
    have hTail := ih b hAlt'.2
      (fun x hx => hLocal x (List.mem_cons_of_mem _ hx))
      (fun x hx => hZero x (List.mem_cons_of_mem _ hx))
    exact centered_fockColorLocal_changes_head a.1 b.1 hAlt'.1 a.2
      (hLocal a (by simp)) (hZero a (by simp)) _ hTail

theorem fockColorLocalAlgebras_free :
    FreelyIndependentSubalgebras fockVacuumState.toLinearMap (fockColorLocalAlgebra (κ := κ)) := by
  intro n i x hAlt hMem hZero
  let L := List.ofFn (fun k => (i k, x k))
  have hAltL : L.IsChain (fun a b => a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk'' : k + 1 < n + 1 := by simpa only [L, List.length_ofFn] using hk
    have hk' : k < n := by omega
    simpa only [L, List.getElem_ofFn, Fin.castSucc_mk, Fin.succ_mk] using hAlt ⟨k, hk'⟩
  have hLocalL : ∀ b ∈ L, FockColorLocal b.1 b.2 := by
    intro b hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    exact hMem k
  have hZeroL : ∀ b ∈ L, fockVacuumState b.2 = 0 := by
    intro b hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    exact hZero k
  have hne : L ≠ [] := by simp [L]
  obtain ⟨a, K, hL⟩ := List.exists_cons_of_ne_nil hne
  have hHead := alternating_fockColorLocal_product_head a K (hL ▸ hAltL)
    (hL ▸ hLocalL) (hL ▸ hZeroL)
  have hCoord := fockHeadColorSpace_vacuum_coordinate a.1 _ hHead
  change fockVacuumState (List.ofFn x).prod = 0
  rw [fockVacuumState_coordinate]
  have hMap : (a :: K).map Prod.snd = List.ofFn x := by
    rw [← hL]
    dsimp [L]
    rw [← List.ofFn_comp']
  simpa only [hMap] using hCoord

def fockGeneratorLocalAlgebra (i : κ) : Subalgebra ℂ (fockCircularCStarAlgebra κ) :=
  (fockColorLocalAlgebra i).comap (fockCircularCStarAlgebra κ).toSubalgebra.val

theorem fockGeneratorLocalAlgebras_free :
    FreelyIndependentSubalgebras (fockCircularCStarState κ).toLinearMap
      (fockGeneratorLocalAlgebra (κ := κ)) :=
  freelyIndependentSubalgebras_comap (fockCircularCStarState κ).toLinearMap
    fockVacuumState.toLinearMap (fockColorLocalAlgebra (κ := κ))
    (fockCircularCStarAlgebra κ).toSubalgebra.val (fun _ => rfl) fockColorLocalAlgebras_free

theorem fockCircularGenerator_mem_local (i : κ) :
    fockCircularGenerator i ∈ fockGeneratorLocalAlgebra i := fockColorLocal_circular i

theorem fockCircularGenerator_star_mem_local (i : κ) :
    star (fockCircularGenerator i) ∈ fockGeneratorLocalAlgebra i := fockColorLocal_circular_star i

end EllipticLaw.Abstract
