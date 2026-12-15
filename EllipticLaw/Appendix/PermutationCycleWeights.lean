module

public import EllipticLaw.Appendix.CycleFactorReversal
public import EllipticLaw.Appendix.CycleWeights

/-!
# Appendix A.1: the explicit permutation cycle multipliers

Ascent and descent counts use the ambient linear order. Reversing a cycle
exchanges these counts and leaves its real cycle weight unchanged.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def cycleRiseCount (c : Equiv.Perm ι) : ℕ := (Finset.univ.filter (fun i => i < c i)).card
def cycleFallCount (c : Equiv.Perm ι) : ℕ := (Finset.univ.filter (fun i => c i < i)).card

theorem cycleRiseCount_add_cycleFallCount (c : Equiv.Perm ι) :
    cycleRiseCount c + cycleFallCount c = c.support.card := by
  have hd : Disjoint (Finset.univ.filter (fun i => i < c i))
      (Finset.univ.filter (fun i => c i < i)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact lt_asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hu : (Finset.univ.filter (fun i => i < c i)) ∪
      (Finset.univ.filter (fun i => c i < i)) = c.support := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
    constructor
    · exact fun h => h.elim (fun h => ne_of_gt h) (fun h => ne_of_lt h)
    · intro h
      exact (lt_or_gt_of_ne h).symm
  rw [cycleRiseCount, cycleFallCount, ← Finset.card_union_of_disjoint hd, hu]

theorem cycleRiseCount_inverse (c : Equiv.Perm ι) : cycleRiseCount c = cycleFallCount c⁻¹ := by
  unfold cycleRiseCount cycleFallCount
  apply Finset.card_bij (fun i _ => c i)
  · intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  · intro i _ j _ h
    exact c.injective h
  · intro j hj
    refine ⟨c.symm j, ?_, c.apply_symm_apply j⟩
    simpa using (Finset.mem_filter.mp hj).2

theorem cycleFallCount_inverse (c : Equiv.Perm ι) : cycleFallCount c = cycleRiseCount c⁻¹ := by
  simpa using (cycleRiseCount_inverse c⁻¹).symm

theorem cycleWeight_swap (κ : ℂ) (p q : ℕ) : cycleWeight κ p q = cycleWeight κ q p := by
  unfold cycleWeight
  have heq : κ ^ q * conj κ ^ p = conj (κ ^ p * conj κ ^ q) := by
    simp only [map_mul, map_pow, starRingEnd_self_apply]
    ring
  rw [heq, Complex.conj_re]

def directedCycleWeight (κ : ℂ) (c : Equiv.Perm ι) : ℝ :=
  cycleWeight κ (cycleRiseCount c) (cycleFallCount c)

theorem directedCycleWeight_inverse (κ : ℂ) (c : Equiv.Perm ι) :
    directedCycleWeight κ c⁻¹ = directedCycleWeight κ c := by
  unfold directedCycleWeight
  rw [← cycleRiseCount_inverse, ← cycleFallCount_inverse, cycleWeight_swap]

def transpositionCycleCount (σ : Equiv.Perm ι) : ℕ :=
  (σ.cycleFactorsFinset.filter (fun c => c.support.card = 2)).card

def permutationCycleWeight (γ : ℝ) (κ : ℂ) (σ : Equiv.Perm ι) : ℝ :=
  γ ^ transpositionCycleCount σ * ∏ c ∈ longCycleFactors σ, directedCycleWeight κ c

theorem directedCycleWeight_pos {κ : ℂ} (hκ : ‖κ‖ < 1)
    {c : Equiv.Perm ι} (hc : 1 ≤ c.support.card) : 0 < directedCycleWeight κ c := by
  apply cycleWeight_pos hκ
  rw [cycleRiseCount_add_cycleFallCount]
  exact hc

theorem permutationCycleWeight_pos {γ : ℝ} (hγ : 0 < γ) {κ : ℂ} (hκ : ‖κ‖ < 1)
    (σ : Equiv.Perm ι) : 0 < permutationCycleWeight γ κ σ := by
  apply mul_pos (pow_pos hγ _)
  apply Finset.prod_pos
  intro c hc
  exact directedCycleWeight_pos hκ (by have h := (Finset.mem_filter.mp hc).2; omega)

theorem reversedCycleFactor_directedWeight (κ : ℂ) (F : Finset (Equiv.Perm ι))
    (c : Equiv.Perm ι) : directedCycleWeight κ (reversedCycleFactor F c) = directedCycleWeight κ c := by
  unfold reversedCycleFactor
  split_ifs
  · exact directedCycleWeight_inverse κ c
  · rfl

theorem transpositionCycleCount_cycleReversal (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    transpositionCycleCount (cycleReversal σ F) = transpositionCycleCount σ := by
  classical
  unfold transpositionCycleCount
  have heq : ((cycleReversal σ F).cycleFactorsFinset.filter (fun c => c.support.card = 2)) =
      (σ.cycleFactorsFinset.filter (fun c => c.support.card = 2)).image (reversedCycleFactor F) := by
    ext p
    simp only [Finset.mem_filter, cycleFactors_cycleReversal, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hcard⟩
      exact ⟨c, ⟨hc, by simpa only [reversedCycleFactor_support] using hcard⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hcard⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, by simpa only [reversedCycleFactor_support] using hcard⟩
  rw [heq, Finset.card_image_of_injOn]
  exact fun c hc d hd h => reversedCycleFactor_injective_on_factors σ F
    (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 h

theorem permutationCycleWeight_cycleReversal (γ : ℝ) (κ : ℂ) (σ : Equiv.Perm ι)
    (F : Finset (Equiv.Perm ι)) :
    permutationCycleWeight γ κ (cycleReversal σ F) = permutationCycleWeight γ κ σ := by
  classical
  unfold permutationCycleWeight
  rw [transpositionCycleCount_cycleReversal, longCycles_cycleReversal, Finset.prod_image]
  · simp_rw [reversedCycleFactor_directedWeight]
  · intro c hc d hd h
    exact reversedCycleFactor_injective_on_factors σ F
      (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 h

end EllipticLaw
