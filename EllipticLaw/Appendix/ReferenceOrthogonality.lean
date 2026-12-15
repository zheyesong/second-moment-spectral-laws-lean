module

public import EllipticLaw.Appendix.SecondMomentUniversality

/-!
# Appendix A.1: orthogonality for zero conjugated covariance

When `kappa = 0`, distinct active permutations are orthogonal even when they
have the same unordered support. This is the mechanism behind the permanent
coefficient in the Gaussian reference formula.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {n : ℕ}

theorem SupportCompatible.supportPairKernel_zero_of_opposite (P : PairLaw)
    (hκ : P.kappa = 0) (S : Profile (Fin n))
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (e : UpperEdge n) (he : Sum.inr e ∈ B)
    (hdir : ¬(σ e.1.2 = e.1.1 ↔ π e.1.2 = e.1.1)) :
    supportPairKernel P S σ π e = 0 := by
  have hs := (hσ.2 e).1 he
  have hp := (hπ.2 e).1 he
  have ht := hσ.active_transposition_iff hπ e he
  by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
    by_cases hv : π e.1.2 = e.1.1 <;> by_cases hk : π e.1.1 = e.1.2 <;>
    simp_all [supportPairKernel]

theorem SupportCompatible.activeGramKernel_zero_of_disagreement (P : PairLaw)
    (hκ : P.kappa = 0) (S : Profile (Fin n))
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B)
    (i : Fin n) (hi : i ∈ supportVertices B) (hdiff : σ i ≠ π i) :
    activeGramKernel P S B σ π = 0 := by
  have hn : σ i ≠ i := by
    intro hfix
    exact hdiff (hfix.trans ((hσ.fixed_iff_on_active hπ i hi).mp hfix).symm)
  have hex : ∃ e : UpperEdge n, Sum.inr e ∈ B ∧
      ¬(σ e.1.2 = e.1.1 ↔ π e.1.2 = e.1.1) := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · let e : UpperEdge n := ⟨(σ i, i), hlt⟩
      refine ⟨e, (hσ.pair_active_iff e).mpr
        ⟨Or.inl rfl, hσ.mapsTo_active_vertices i hi⟩, ?_⟩
      change ¬(σ i = σ i ↔ π i = σ i)
      exact fun h => hdiff (h.mp rfl).symm
    · let e : UpperEdge n := ⟨(i, σ i), hgt⟩
      have he : Sum.inr e ∈ B := (hσ.pair_active_iff e).mpr ⟨Or.inr rfl, hi⟩
      have hp : π e.1.2 = e.1.1 := ((hπ.2 e).1 he).resolve_right (Ne.symm hdiff)
      have hs : σ e.1.2 ≠ e.1.1 := by
        intro hb
        have ht := (hσ.active_transposition_iff hπ e he).mp ⟨rfl, hb⟩
        exact hdiff ht.1.symm
      exact ⟨e, he, fun h => hs (h.mpr hp)⟩
  obtain ⟨e, he, hdir⟩ := hex
  unfold activeGramKernel
  have hz : (∏ e : UpperEdge n, if Sum.inr e ∈ B then supportPairKernel P S σ π e else 1) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [ite_eq_left he]
    exact hσ.supportPairKernel_zero_of_opposite P hκ S hπ e he hdir
  rw [hz, mul_zero]

theorem activeGramKernel_zero_of_distinct (P : PairLaw) (hκ : P.kappa = 0)
    (S : Profile (Fin n)) (B : Finset (MatrixBlockIndex n))
    (ρ η : ActiveCyclePermutation B) (hne : ρ ≠ η) :
    activeGramKernel P S B
      (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))
      (η.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) = 0 := by
  classical
  have hex : ∃ i : ActiveVertices B, ρ.1 i ≠ η.1 i := by
    by_contra h
    push Not at h
    exact hne (Subtype.ext (Equiv.ext h))
  obtain ⟨i, hi⟩ := hex
  apply ρ.property.activeGramKernel_zero_of_disagreement P hκ S η.property i i.property
  rw [Equiv.Perm.subtypeCongr.left_apply_subtype, Equiv.Perm.subtypeCongr.left_apply_subtype]
  exact fun h => hi (Subtype.ext h)

theorem permutation_sign_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * conj ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem activeSupportWeight_eq_diagonal_kernel_sum (P : PairLaw) (D : DiagonalLaw)
    (hκ : P.kappa = 0) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    (B : Finset (MatrixBlockIndex n)) :
    (activeSupportWeight P D S B : ℂ) =
      ∑ ρ : ActiveCyclePermutation B, activeGramKernel P S B
        (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))
        (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) := by
  classical
  rw [activeSupportWeight_eq_gram_sum P D S hS B]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Finset.sum_eq_single ρ]
  · rw [permutation_sign_gram, one_mul]
  · intro η _ hη
    rw [activeGramKernel_zero_of_distinct P hκ S B ρ η (Ne.symm hη), mul_zero]
  · simp

end EllipticLaw
