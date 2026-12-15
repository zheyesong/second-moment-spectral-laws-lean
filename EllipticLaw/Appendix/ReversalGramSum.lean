module

public import EllipticLaw.Appendix.ReversalGramFactors
public import EllipticLaw.Appendix.ActiveCycleReversalEquiv
public import EllipticLaw.Appendix.ReferenceOrthogonality
public import EllipticLaw.Appendix.ActiveActivityFactors

/-!
# Appendix A.1: evaluating the complete orientation Gram sum

All signs in one support class agree. Reindexing both orientations by subsets
of long cycles reduces the squared norm to independent two-orientation sums.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem product_orientation_factors_on_long (σ : Equiv.Perm ι) (χ : Equiv.Perm ι → ℂ)
    (F G : Finset {c // c ∈ longCycleFactors σ}) :
    (∏ c ∈ longCycleFactors σ, orientationGramFactor χ
      ((longCycleChoiceEquivFinset σ).symm F).1 ((longCycleChoiceEquivFinset σ).symm G).1 c) =
      ∏ c : {c // c ∈ longCycleFactors σ}, orientationGramFactor (fun c => χ c.1) F G c := by
  classical
  calc
    _ = ∏ c : {c // c ∈ longCycleFactors σ}, orientationGramFactor χ
        ((longCycleChoiceEquivFinset σ).symm F).1 ((longCycleChoiceEquivFinset σ).symm G).1 c.1 :=
      Finset.prod_subtype _ (fun _ => Iff.rfl) _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro c _
      unfold orientationGramFactor
      simp only [mem_longCycleChoice_of_finset σ F c c.property,
        mem_longCycleChoice_of_finset σ G c c.property]

variable {n : ℕ}

theorem activeSupportWeight_eq_kernel_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (B : Finset (MatrixBlockIndex n)) :
    (activeSupportWeight P D S B : ℂ) =
      ∑ ρ : ActiveCyclePermutation B, ∑ η : ActiveCyclePermutation B,
        activeGramKernel P S B (activeExtension ρ) (activeExtension η) := by
  rw [activeSupportWeight_eq_gram_sum P D S hS B]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro η _
  rw [activeCyclePermutation_sign_eq η ρ, permutation_sign_gram, one_mul]

/-- Closed evaluation of a support component after choosing any one of its
active orientations. Each long cycle contributes exactly `2 w(c)`. -/
theorem activeSupportWeight_eq_chosen_cycle_product (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (B : Finset (MatrixBlockIndex n))
    (ρ : ActiveCyclePermutation B) :
    (activeSupportWeight P D S B : ℂ) =
      activeGramKernel P S B (activeExtension ρ) (activeExtension ρ) *
        (2 : ℂ) ^ (longCycleFactors (activeExtension ρ)).card *
          ∏ c ∈ longCycleFactors (activeExtension ρ), (directedCycleWeight P.kappa c : ℂ) := by
  classical
  let σ := activeExtension ρ
  let C := {c // c ∈ longCycleFactors σ}
  let e := activeOrientationEquiv ρ
  let K (a b : ActiveCyclePermutation B) := activeGramKernel P S B (activeExtension a) (activeExtension b)
  have hreindex : (∑ a : ActiveCyclePermutation B, ∑ b : ActiveCyclePermutation B, K a b) =
      ∑ F : Finset C, ∑ G : Finset C, K (e F) (e G) := by
    symm
    calc
      _ = ∑ F : Finset C, ∑ b : ActiveCyclePermutation B, K (e F) b := by
        apply Finset.sum_congr rfl
        intro F _
        exact e.sum_comp (fun b => K (e F) b)
      _ = _ := e.sum_comp (fun a => ∑ b : ActiveCyclePermutation B, K a b)
  have hterm (F G : Finset C) : K (e F) (e G) = activeGramKernel P S B σ σ *
      ∏ c : C, orientationGramFactor (fun c : C => cycleCorrelation P.kappa c.1) F G c := by
    dsimp [K, e]
    rw [activeExtension_activeOrientationEquiv, activeExtension_activeOrientationEquiv,
      ρ.property.activeGramKernel_reversal_cycle_factors P S]
    congr 1
    exact product_orientation_factors_on_long σ (cycleCorrelation P.kappa) F G
  have hprod : (∏ c : C, ((1 + (cycleCorrelation P.kappa c.1).re : ℝ) : ℂ)) =
      ∏ c ∈ longCycleFactors σ, (directedCycleWeight P.kappa c : ℂ) := by
    simp_rw [cycleCorrelation_re]
    exact (Finset.prod_subtype (longCycleFactors σ) (fun _ => Iff.rfl)
      (fun c : Equiv.Perm (Fin n) => (directedCycleWeight P.kappa c : ℂ))).symm
  have hcard : Fintype.card C = (longCycleFactors σ).card := Fintype.card_coe _
  rw [activeSupportWeight_eq_kernel_sum P D S hS B]
  change (∑ a : ActiveCyclePermutation B, ∑ b : ActiveCyclePermutation B, K a b) = _
  rw [hreindex]
  simp_rw [hterm]
  calc
    _ = activeGramKernel P S B σ σ *
        ∑ F : Finset C, ∑ G : Finset C,
          ∏ c : C, orientationGramFactor (fun c : C => cycleCorrelation P.kappa c.1) F G c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [orientationGramFactor_double_sum, hcard, hprod, ← mul_assoc]

end EllipticLaw
