module

public import EllipticLaw.Abstract.Freeness
public import Mathlib.Topology.Algebra.Algebra

/-! # Freeness extends through closures for separately continuous multiplication

This version also applies to the weak operator topology. It extends one
coordinate at a time and never requires joint continuity of multiplication.
-/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem separatelyContinuous_zero_on_pi_closure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace E] (F : (ι → E) → ℂ) (S : ι → Set E)
    (hCont : ∀ x i, Continuous (fun t => F (Function.update x i t)))
    (hOn : ∀ x, (∀ i, x i ∈ S i) → F x = 0)
    (x : ι → E) (hx : ∀ i, x i ∈ closure (S i)) : F x = 0 := by
  have main : ∀ J : Finset ι, ∀ y : ι → E,
      (∀ i ∈ J, y i ∈ closure (S i)) → (∀ i ∉ J, y i ∈ S i) → F y = 0 := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro y hy hy'; exact hOn y (fun i => hy' i (by simp))
    | @insert j J hj ih =>
      intro y hy hy'
      have hClosed : IsClosed {t | F (Function.update y j t) = 0} :=
        isClosed_eq (hCont y j) continuous_const
      have hSub : S j ⊆ {t | F (Function.update y j t) = 0} := by
        intro t ht
        apply ih (Function.update y j t)
        · intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [Function.update_of_ne hij]
          exact hy i (Finset.mem_insert_of_mem hi)
        · intro i hi
          by_cases hij : i = j
          · subst i; simpa using ht
          · rw [Function.update_of_ne hij]
            exact hy' i (by simp [hi, hij])
      have h := hClosed.closure_subset_iff.mpr hSub (hy j (by simp))
      simpa using h
  exact main Finset.univ x (fun i _ => hx i) (by simp)

theorem continuous_list_product_update {ι A : Type*} [DecidableEq ι]
    [Monoid A] [TopologicalSpace A] [SeparatelyContinuousMul A]
    (L : List ι) (hL : L.Nodup) (x : ι → A) (j : ι) :
    Continuous (fun t => (L.map (Function.update x j t)).prod) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    have hnodup := List.nodup_cons.mp hL
    by_cases hij : i = j
    · subst i
      have hTail (t : A) : L.map (Function.update x j t) = L.map x := by
        apply List.map_congr_left
        intro k hk
        have hkj : k ≠ j := fun h => hnodup.1 (h ▸ hk)
        exact Function.update_of_ne hkj _ _
      simpa only [List.map_cons, List.prod_cons, Function.update_self, hTail, id_eq] using
        (continuous_id.mul_const (L.map x).prod)
    · simpa only [List.map_cons, List.prod_cons, Function.update_of_ne hij] using
        (ih hnodup.2).const_mul (x i)

variable {κ A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [IsSemitopologicalRing A] [ContinuousSMul ℂ A]

theorem freelyIndependentSubalgebras_separateClosure
    (φ : A →ₗ[ℂ] ℂ) (hContφ : Continuous φ) (hφ : φ 1 = 1)
    (S : κ → Subalgebra ℂ A) (hFree : FreelyIndependentSubalgebras φ S) :
    FreelyIndependentSubalgebras φ (fun i => (S i).topologicalClosure) := by
  intro n i x hAlt hMem hZero
  let center : A → A := fun t => t - φ t • 1
  have hCenter : Continuous center := continuous_id.sub (hContφ.smul continuous_const)
  let F : (Fin (n + 1) → A) → ℂ := fun y => φ (List.ofFn (fun k => center (y k))).prod
  have hCont : ∀ y j, Continuous (fun t => F (Function.update y j t)) := by
    intro y j
    have hProd := continuous_list_product_update (List.ofFn (id : Fin (n + 1) → Fin (n + 1)))
      (List.nodup_ofFn.mpr Function.injective_id) (fun k => center (y k)) j
    have hEq (t : A) :
        (fun k => center (Function.update y j t k)) =
          Function.update (fun k => center (y k)) j (center t) := by
      funext k
      by_cases hkj : k = j
      · subst k; simp
      · simp only [Function.update_of_ne hkj]
    have h := hContφ.comp (hProd.comp hCenter)
    simpa only [F, ← List.ofFn_comp', Function.comp_def, id_eq, hEq] using h
  have hOn : ∀ y, (∀ k, y k ∈ S (i k)) → F y = 0 := by
    intro y hy
    apply hFree n i (fun k => center (y k)) hAlt
    · intro k
      exact (S (i k)).sub_mem (hy k) ((S (i k)).smul_mem (S (i k)).one_mem (φ (y k)))
    · intro k
      change φ (y k - φ (y k) • (1 : A)) = 0
      rw [map_sub, map_smul, hφ]
      simp
  have h := separatelyContinuous_zero_on_pi_closure F (fun k => (S (i k) : Set A))
    hCont hOn x hMem
  have hcx : (fun k => center (x k)) = x := by
    funext k
    simp only [center, hZero k, zero_smul, sub_zero]
  simpa only [F, hcx] using h

end EllipticLaw.Abstract
