module

public import EllipticLaw.Appendix.PermutationActivity
public import EllipticLaw.Appendix.ActiveTranspositions

/-!
# Appendix A.1: extracting profile activities and transposition variances

The diagonal active Gram kernel factors as the ordinary permutation activity
times `gamma` for every active transposition. The profile activity is the
same for all orientations of one unordered support.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}

def pureSupportKernel (S : Profile (Fin n)) (B : Finset (MatrixBlockIndex n))
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  (∏ i : Fin n, if Sum.inl i ∈ B then (S i i : ℂ) else 1) *
    ∏ e : UpperEdge n, if Sum.inr e ∈ B then
      (if σ e.1.2 = e.1.1 ∧ σ e.1.1 = e.1.2 then ((S e.1.1 e.1.2 ^ 2 : ℝ) : ℂ)
        else (S e.1.1 e.1.2 : ℂ)) else 1

theorem SupportCompatible.masked_pair_factor_pure
    (S : Profile (Fin n)) {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (e : UpperEdge n) :
    ((if σ e.1.2 = e.1.1 then
      (maskedActivityProfile S (supportVertices B) e.1.1 e.1.2 : ℂ) else 1) *
      (if σ e.1.1 = e.1.2 then
      (maskedActivityProfile S (supportVertices B) e.1.1 e.1.2 : ℂ) else 1)) =
      if Sum.inr e ∈ B then
        (if σ e.1.2 = e.1.1 ∧ σ e.1.1 = e.1.2 then ((S e.1.1 e.1.2 ^ 2 : ℝ) : ℂ)
          else (S e.1.1 e.1.2 : ℂ)) else 1 := by
  by_cases he : Sum.inr e ∈ B
  · have hf := pair_fst_mem_supportVertices he
    have hs := pair_snd_mem_supportVertices he
    have hsel := (hσ.2 e).1 he
    by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
      simp_all [maskedActivityProfile, pow_two]
  · have hiff := (hσ.2 e).2 he
    by_cases hu : σ e.1.2 = e.1.1
    · have hl := hiff.mp hu
      have hi := hσ.inactive_transposition_not_active e he hl hu
      simp [he, hu, hl, maskedActivityProfile, hi.1]
    · have hl : σ e.1.1 ≠ e.1.2 := fun h => hu (hiff.mpr h)
      simp [he, hu, hl]

theorem SupportCompatible.pureSupportKernel_eq_activity
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i)
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hσ : SupportCompatible σ B) :
    pureSupportKernel S B σ = ∏ i : ActiveVertices B, (S (σ i) i : ℂ) := by
  classical
  have hf := permutation_weight_factorization
    (fun i j : Fin n => (maskedActivityProfile S (supportVertices B) i j : ℂ))
    (fun i j => congrArg Complex.ofReal (maskedActivityProfile_symmetric S _ hsym i j)) σ
  simp_rw [hσ.masked_diagonal_factor S, hσ.masked_pair_factor_pure S] at hf
  change _ = pureSupportKernel S B σ at hf
  rw [← hf]
  have hp : (∏ i : Fin n, (maskedActivityProfile S (supportVertices B) (σ i) i : ℂ)) =
      ∏ i : Fin n, if i ∈ supportVertices B then (S (σ i) i : ℂ) else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ supportVertices B
    · simp [maskedActivityProfile, hi, hσ.mapsTo_active_vertices i hi]
    · simp [maskedActivityProfile, hi]
  rw [hp, ← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) _

theorem activeGramKernel_diagonal_extract_gamma (P : PairLaw) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) (σ : Equiv.Perm (Fin n)) :
    activeGramKernel P S B σ σ = pureSupportKernel S B σ *
      (P.gamma : ℂ) ^ activeTranspositionCount B σ := by
  classical
  have hpair (e : UpperEdge n) :
      (if Sum.inr e ∈ B then supportPairKernel P S σ σ e else 1) =
      (if Sum.inr e ∈ B then
        (if σ e.1.2 = e.1.1 ∧ σ e.1.1 = e.1.2 then ((S e.1.1 e.1.2 ^ 2 : ℝ) : ℂ)
          else (S e.1.1 e.1.2 : ℂ)) else 1) *
      (if e ∈ activeTranspositionEdges B σ then (P.gamma : ℂ) else 1) := by
    by_cases he : Sum.inr e ∈ B <;> by_cases hu : σ e.1.2 = e.1.1 <;>
      by_cases hl : σ e.1.1 = e.1.2 <;>
      simp [he, hu, hl, supportPairKernel, activeTranspositionEdges]
  unfold activeGramKernel
  simp_rw [hpair]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const]
  simp only [pureSupportKernel, activeTranspositionCount, mul_assoc]

theorem SupportCompatible.pureSupportKernel_eq
    (S : Profile (Fin n)) {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B) :
    pureSupportKernel S B σ = pureSupportKernel S B π := by
  unfold pureSupportKernel
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : Sum.inr e ∈ B
  · have ht := hσ.active_transposition_iff hπ e he
    have ht' : (σ e.1.2 = e.1.1 ∧ σ e.1.1 = e.1.2) ↔
        (π e.1.2 = e.1.1 ∧ π e.1.1 = e.1.2) := by tauto
    simp only [he, ite_true, ht']
  · simp [he]

end EllipticLaw
