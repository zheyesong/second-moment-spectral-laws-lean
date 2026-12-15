module

public import EllipticLaw.Appendix.PermutationFactors
public import EllipticLaw.Appendix.ActiveGramKernel

/-!
# Appendix A.1: diagonal Gram weights are permutation activities

An unordered transposition uses its profile entry twice; every other selected
edge uses it once. This is exactly the product of profile entries along the
active permutation.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

theorem permutation_weight_factorization {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [CommMonoid M] (W : ι → ι → M) (hsym : ∀ i j, W i j = W j i) (σ : Equiv.Perm ι) :
    (∏ i, W (σ i) i) =
      (∏ i, if σ i = i then W i i else 1) *
        ∏ e : OrderedEdge ι,
          (if σ e.1.2 = e.1.1 then W e.1.1 e.1.2 else 1) *
          (if σ e.1.1 = e.1.2 then W e.1.1 e.1.2 else 1) := by
  classical
  have hentry (i : ι) : W (σ i) i =
      (if σ i = i then W i i else 1) *
      (if h : σ i < i then W (σ i) i else 1) *
      (if h : i < σ i then W i (σ i) else 1) := by
    rcases lt_trichotomy (σ i) i with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, hsym i (σ i)]
  calc
    _ = ∏ i, (if σ i = i then W i i else 1) *
        (if h : σ i < i then W (σ i) i else 1) *
        (if h : i < σ i then W i (σ i) else 1) :=
      Finset.prod_congr rfl (fun i _ => hentry i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_upper_selection σ (fun e : OrderedEdge ι => W e.1.1 e.1.2),
    prod_lower_selection σ (fun e : OrderedEdge ι => W e.1.1 e.1.2),
    Finset.prod_mul_distrib]
      exact mul_assoc _ _ _

variable {n : ℕ}

def maskedActivityProfile (S : Profile (Fin n)) (I : Finset (Fin n)) : Profile (Fin n) :=
  fun i j => if i ∈ I ∧ j ∈ I then S i j else 1

theorem maskedActivityProfile_symmetric (S : Profile (Fin n)) (I : Finset (Fin n))
    (hsym : ∀ i j, S i j = S j i) :
    ∀ i j, maskedActivityProfile S I i j = maskedActivityProfile S I j i := by
  intro i j
  simp only [maskedActivityProfile, and_comm, hsym i j]

theorem SupportCompatible.masked_diagonal_factor
    (S : Profile (Fin n)) {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (i : Fin n) :
    (if σ i = i then (maskedActivityProfile S (supportVertices B) i i : ℂ) else 1) =
      if Sum.inl i ∈ B then (S i i : ℂ) else 1 := by
  unfold maskedActivityProfile
  simp only [hσ.diagonal_active_iff]
  by_cases hf : σ i = i <;> by_cases hi : i ∈ supportVertices B <;> simp [hf, hi]

theorem SupportCompatible.masked_pair_factor (P : PairLaw) (hγ : P.gamma = 1)
    (S : Profile (Fin n)) {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (e : UpperEdge n) :
    ((if σ e.1.2 = e.1.1 then
      (maskedActivityProfile S (supportVertices B) e.1.1 e.1.2 : ℂ) else 1) *
      (if σ e.1.1 = e.1.2 then
      (maskedActivityProfile S (supportVertices B) e.1.1 e.1.2 : ℂ) else 1)) =
        if Sum.inr e ∈ B then supportPairKernel P S σ σ e else 1 := by
  by_cases he : Sum.inr e ∈ B
  · have hf := pair_fst_mem_supportVertices he
    have hs := pair_snd_mem_supportVertices he
    have hsel := (hσ.2 e).1 he
    by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
      simp_all [maskedActivityProfile, supportPairKernel, pow_two]
  · have hiff := (hσ.2 e).2 he
    by_cases hu : σ e.1.2 = e.1.1
    · have hl := hiff.mp hu
      have hi := hσ.inactive_transposition_not_active e he hl hu
      simp [he, hu, hl, maskedActivityProfile, hi.1]
    · have hl : σ e.1.1 ≠ e.1.2 := fun h => hu (hiff.mpr h)
      simp [he, hu, hl]

/-- With unit centered-transposition variance, the diagonal Gram kernel is the
usual profile activity of the active induced permutation. -/
theorem SupportCompatible.activeGramKernel_diagonal (P : PairLaw) (hγ : P.gamma = 1)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i)
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hσ : SupportCompatible σ B) :
    activeGramKernel P S B σ σ = ∏ i : ActiveVertices B, (S (σ i) i : ℂ) := by
  classical
  have hf := permutation_weight_factorization
    (fun i j : Fin n => (maskedActivityProfile S (supportVertices B) i j : ℂ))
    (fun i j => congrArg Complex.ofReal (maskedActivityProfile_symmetric S _ hsym i j)) σ
  simp_rw [hσ.masked_diagonal_factor S, hσ.masked_pair_factor P hγ S] at hf
  change _ = activeGramKernel P S B σ σ at hf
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

end EllipticLaw
