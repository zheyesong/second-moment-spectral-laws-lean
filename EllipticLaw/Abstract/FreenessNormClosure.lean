module

public import EllipticLaw.Abstract.Freeness
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.NhdsWithin

/-! # Freeness passes to norm closures by continuous centering -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {κ A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem continuous_ofFn_product {n : ℕ} :
    Continuous (fun x : Fin n → A => (List.ofFn x).prod) := by
  have h := continuous_list_prod (List.ofFn (id : Fin n → Fin n))
    (fun k _ => (continuous_apply k : Continuous (fun x : Fin n → A => x k)))
  simpa only [← List.ofFn_comp', Function.comp_def, id_eq] using h

theorem freelyIndependentSubalgebras_topologicalClosure
    (φ : A →L[ℂ] ℂ) (hφ : φ 1 = 1) (S : κ → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ.toLinearMap S) :
    FreelyIndependentSubalgebras φ.toLinearMap (fun i => (S i).topologicalClosure) := by
  intro n i x hAlt hMem hZero
  let center : (Fin (n + 1) → A) → (Fin (n + 1) → A) :=
    fun y k => y k - φ (y k) • (1 : A)
  have hContCenter : Continuous center := by
    apply continuous_pi
    intro k
    exact (continuous_apply k).sub ((φ.continuous.comp (continuous_apply k)).smul continuous_const)
  let F : (Fin (n + 1) → A) → ℂ := fun y => φ (List.ofFn (center y)).prod
  have hContF : Continuous F := φ.continuous.comp (continuous_ofFn_product.comp hContCenter)
  have hClosed : IsClosed {y | F y = 0} := isClosed_eq hContF continuous_const
  have hOn : Set.pi Set.univ (fun k => (S (i k) : Set A)) ⊆ {y | F y = 0} := by
    intro y hy
    apply hFree n i (center y) hAlt
    · intro k
      exact (S (i k)).sub_mem (hy k (Set.mem_univ k))
        ((S (i k)).smul_mem (S (i k)).one_mem (φ (y k)))
    · intro k
      change φ (y k - φ (y k) • (1 : A)) = 0
      rw [map_sub, map_smul, hφ]
      simp
  have hxClosure : x ∈ closure (Set.pi Set.univ (fun k => (S (i k) : Set A))) := by
    apply mem_closure_pi.mpr
    intro k hk
    exact hMem k
  have hFx : F x = 0 := hClosed.closure_subset_iff.mpr hOn hxClosure
  have hc : center x = x := by
    funext k
    change x k - φ (x k) • (1 : A) = x k
    rw [show φ (x k) = 0 from hZero k, zero_smul, sub_zero]
  change φ (List.ofFn x).prod = 0
  simpa only [F, hc] using hFx

end EllipticLaw.Abstract
