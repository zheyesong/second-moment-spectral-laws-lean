module

public import EllipticLaw.Appendix.SupportRigidity
public import EllipticLaw.Appendix.CanonicalSupport

/-!
# Appendix A.1: independent reversal of permutation cycles

Choose any collection of cycles and reverse their orientations. The result
is a permutation with exactly the same unordered edges and fixed points.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cycleOf_inverse_apply (σ : Equiv.Perm ι) (i : ι) :
    σ.cycleOf (σ.symm i) = σ.cycleOf i := by
  have h := σ.cycleOf_self_apply (σ.symm i)
  simpa only [Equiv.apply_symm_apply] using h.symm

def cycleReversal (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) : Equiv.Perm ι where
  toFun i := if σ.cycleOf i ∈ F then σ.symm i else σ i
  invFun i := if σ.cycleOf i ∈ F then σ i else σ.symm i
  left_inv i := by
    by_cases hi : σ.cycleOf i ∈ F
    · simp only [hi, ite_true, cycleOf_inverse_apply, Equiv.apply_symm_apply]
    · simp only [hi, ite_false, Equiv.Perm.cycleOf_self_apply, Equiv.symm_apply_apply]
  right_inv i := by
    by_cases hi : σ.cycleOf i ∈ F
    · simp only [hi, ite_true, Equiv.Perm.cycleOf_self_apply, Equiv.symm_apply_apply]
    · simp only [hi, ite_false, cycleOf_inverse_apply, Equiv.apply_symm_apply]

theorem cycleReversal_apply (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) (i : ι) :
    cycleReversal σ F i = if σ.cycleOf i ∈ F then σ.symm i else σ i := rfl

theorem cycleReversal_fixed_iff (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) (i : ι) :
    cycleReversal σ F i = i ↔ σ i = i := by
  rw [cycleReversal_apply]
  split_ifs
  · rw [Equiv.symm_apply_eq]
    exact eq_comm
  · exact Iff.rfl

theorem cycleReversal_edge_iff (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) (i j : ι) :
    (cycleReversal σ F i = j ∨ cycleReversal σ F j = i) ↔ (σ i = j ∨ σ j = i) := by
  constructor
  · intro h
    rcases h with h | h
    · rw [cycleReversal_apply] at h
      split_ifs at h with hf
      · exact Or.inr (σ.symm_apply_eq.mp h).symm
      · exact Or.inl h
    · rw [cycleReversal_apply] at h
      split_ifs at h with hf
      · exact Or.inl (σ.symm_apply_eq.mp h).symm
      · exact Or.inr h
  · intro h
    rcases h with h | h
    · have hc : σ.cycleOf j = σ.cycleOf i := by
        rw [← h, Equiv.Perm.cycleOf_self_apply]
      by_cases hf : σ.cycleOf i ∈ F
      · exact Or.inr (by rw [cycleReversal_apply, hc, ite_eq_left hf, ← h, Equiv.symm_apply_apply])
      · exact Or.inl (by rw [cycleReversal_apply, ite_eq_right hf]; exact h)
    · have hc : σ.cycleOf i = σ.cycleOf j := by
        rw [← h, Equiv.Perm.cycleOf_self_apply]
      by_cases hf : σ.cycleOf j ∈ F
      · exact Or.inl (by rw [cycleReversal_apply, hc, ite_eq_left hf, ← h, Equiv.symm_apply_apply])
      · exact Or.inr (by rw [cycleReversal_apply, ite_eq_right hf]; exact h)

theorem cycleReversal_eq_on_involution_vertex (σ : Equiv.Perm ι)
    (F : Finset (Equiv.Perm ι)) (i : ι) (hi : σ (σ i) = i) : cycleReversal σ F i = σ i := by
  rw [cycleReversal_apply]
  split_ifs
  · exact (σ.eq_symm_apply.mpr hi).symm
  · rfl

def cycleRestriction (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) : Equiv.Perm ι where
  toFun i := if σ.cycleOf i ∈ F then σ i else i
  invFun i := if σ.cycleOf i ∈ F then σ.symm i else i
  left_inv i := by
    by_cases hi : σ.cycleOf i ∈ F <;>
      simp only [hi, ite_true, ite_false, Equiv.Perm.cycleOf_self_apply, Equiv.symm_apply_apply]
  right_inv i := by
    by_cases hi : σ.cycleOf i ∈ F <;>
      simp only [hi, ite_true, ite_false, cycleOf_inverse_apply, Equiv.apply_symm_apply]

theorem cycleRestriction_factorization (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    cycleRestriction σ F * cycleRestriction σ Fᶜ = σ := by
  apply Equiv.ext
  intro i
  change (if σ.cycleOf (if σ.cycleOf i ∈ Fᶜ then σ i else i) ∈ F then
    σ (if σ.cycleOf i ∈ Fᶜ then σ i else i) else
    (if σ.cycleOf i ∈ Fᶜ then σ i else i)) = σ i
  by_cases hi : σ.cycleOf i ∈ F <;> simp [hi]

theorem cycleReversal_factorization (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    cycleReversal σ F = (cycleRestriction σ F).symm * cycleRestriction σ Fᶜ := by
  apply Equiv.ext
  intro i
  change (if σ.cycleOf i ∈ F then σ.symm i else σ i) =
    if σ.cycleOf (if σ.cycleOf i ∈ Fᶜ then σ i else i) ∈ F then
      σ.symm (if σ.cycleOf i ∈ Fᶜ then σ i else i) else
      (if σ.cycleOf i ∈ Fᶜ then σ i else i)
  by_cases hi : σ.cycleOf i ∈ F <;> simp [hi]

theorem cycleReversal_sign (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι)) :
    Equiv.Perm.sign (cycleReversal σ F) = Equiv.Perm.sign σ := by
  rw [cycleReversal_factorization, map_mul, Equiv.Perm.sign_symm,
    ← map_mul, cycleRestriction_factorization]

variable {n : ℕ}

theorem cycleBlockSupport_cycleReversal (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (F : Finset (Equiv.Perm (Fin n))) :
    cycleBlockSupport I (cycleReversal σ F) = cycleBlockSupport I σ := by
  ext b
  cases b with
  | inl i => simp only [mem_cycleBlockSupport_diagonal, cycleReversal_fixed_iff]
  | inr e => simp only [mem_cycleBlockSupport_pair, cycleReversal_edge_iff]

theorem SupportCompatible.cycleReversal_compatible
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (F : Finset (Equiv.Perm (Fin n))) :
    SupportCompatible (cycleReversal σ F) B := by
  have hout : ∀ i ∉ supportVertices B, cycleReversal σ F (cycleReversal σ F i) = i := by
    intro i hi
    have htwo := hσ.involutive_on_complement i hi
    have hsi : σ i ∉ supportVertices B := fun h => hi ((hσ.active_vertices_iff i).mp h)
    rw [cycleReversal_eq_on_involution_vertex σ F i htwo,
      cycleReversal_eq_on_involution_vertex σ F (σ i) (hσ.involutive_on_complement _ hsi)]
    exact htwo
  have h := cycleBlockSupport_compatible (supportVertices B) (cycleReversal σ F) hout
  rwa [cycleBlockSupport_cycleReversal, hσ.cycleBlockSupport_eq] at h

end EllipticLaw
