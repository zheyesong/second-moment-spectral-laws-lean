module

public import EllipticLaw.Abstract.ColoredPolynomialBlocks

/-! # Freeness and marginal star laws uniquely determine every joint star moment -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {κ A B : Type*} [Ring A] [Algebra ℂ A] [Star A]
  [Ring B] [Algebra ℂ B] [Star B]

theorem free_block_moments_unique
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (S : κ → Subalgebra ℂ A) (T : κ → Subalgebra ℂ B)
    (hFreeA : FreelyIndependentSubalgebras φ S) (hFreeB : FreelyIndependentSubalgebras ψ T)
    (c : κ → A) (d : κ → B)
    (hMemA : ∀ b : PolynomialBlock κ, blockEval c b ∈ S b.1)
    (hMemB : ∀ b : PolynomialBlock κ, blockEval d b ∈ T b.1)
    (hMarginal : ∀ b : PolynomialBlock κ, φ (blockEval c b) = ψ (blockEval d b))
    (L : List (PolynomialBlock κ)) : φ (blockProduct c L) = ψ (blockProduct d L) := by
  have main : ∀ n : ℕ, ∀ L : List (PolynomialBlock κ), L.length = n →
      φ (blockProduct c L) = ψ (blockProduct d L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L hlen
      by_cases hnil : L = []
      · subst L
        simpa only [blockProduct_nil, hφ, hψ]
      rcases blocks_alternating_or_merge L with hAlt | ⟨P, a, b, Q, hL, hab⟩
      · let m : PolynomialBlock κ → ℂ := fun b => φ (blockEval c b)
        have hAltC : (L.map (centeredBlock m)).IsChain (fun a b => a.1 ≠ b.1) :=
          List.isChain_map_of_isChain (centeredBlock m) (fun _ _ h => h) hAlt
        have hnilC : L.map (centeredBlock m) ≠ [] := by simpa using hnil
        have hzeroA : φ (blockProduct c (L.map (centeredBlock m))) = 0 := by
          apply free_blockProduct_zero φ S hFreeA c _ hnilC hAltC
          · exact fun b _ => hMemA b
          · intro b hb
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
            rw [centeredBlock_eval, map_sub, map_smul, hφ]
            simp [m]
        have hzeroB : ψ (blockProduct d (L.map (centeredBlock m))) = 0 := by
          apply free_blockProduct_zero ψ T hFreeB d _ hnilC hAltC
          · exact fun b _ => hMemB b
          · intro b hb
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
            rw [centeredBlock_eval, map_sub, map_smul, hψ]
            simp only [smul_eq_mul, mul_one]
            exact sub_eq_zero.mpr (hMarginal a).symm
        rw [blockProduct_centering_expansion c m L, blockProduct_centering_expansion d m L,
          map_add, map_add, hzeroA, hzeroB, zero_add, zero_add, map_list_sum, map_list_sum]
        apply congrArg List.sum
        simp only [List.map_map]
        apply List.map_congr_left
        intro t ht
        simp only [Function.comp_def, map_smul]
        rw [ih t.2.length (by rw [← hlen]; exact blockCorrections_shorter m L t ht) t.2 rfl]
      · subst L
        rw [blockProduct_merge c P Q a b hab, blockProduct_merge d P Q a b hab]
        apply ih _ (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega) _ rfl
  exact main L.length L rfl

theorem wordEval_mem_subalgebra {α : Type*} (S : Subalgebra ℂ A) (g : α → A)
    (hg : ∀ k, g k ∈ S) (W : List α) : wordEval g W ∈ S := by
  induction W with
  | nil => exact S.one_mem
  | cons k W ih => exact S.mul_mem (hg k) ih

theorem wordPolynomialEval_mem_subalgebra {α : Type*} (S : Subalgebra ℂ A) (g : α → A)
    (hg : ∀ k, g k ∈ S) (P : WordPolynomial α) : wordPolynomialEval g P ∈ S := by
  induction P with
  | nil => exact S.zero_mem
  | cons p P ih => exact S.add_mem (S.smul_mem (wordEval_mem_subalgebra S g hg p.2) p.1) ih

theorem blockEval_mem_subalgebra (S : κ → Subalgebra ℂ A) (c : κ → A)
    (hc : ∀ k, c k ∈ S k) (hcstar : ∀ k, star (c k) ∈ S k)
    (b : PolynomialBlock κ) : blockEval c b ∈ S b.1 := by
  apply wordPolynomialEval_mem_subalgebra
  intro s
  cases s
  · exact hc _
  · exact hcstar _

end EllipticLaw.Abstract
