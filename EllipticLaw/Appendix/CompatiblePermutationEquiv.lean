module

public import EllipticLaw.Appendix.SupportGeometry

/-!
# Appendix A.1: separating the active permutation and inactive matching

The compatible full permutations are in bijection with an admissible active
permutation and an independent involution on the complementary vertices. The
inactive involution is then summed by the weighted matching polynomial.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {n : ℕ} (B : Finset (MatrixBlockIndex n))

abbrev ActiveVertices := {i : Fin n // i ∈ supportVertices B}
abbrev InactiveVertices := {i : Fin n // i ∉ supportVertices B}

theorem activePermutation_of_subtypeCongr
    (ρ : Equiv.Perm (ActiveVertices B)) (τ : Equiv.Perm (InactiveVertices B))
    (h : SupportCompatible (ρ.subtypeCongr τ) B) : h.activePermutation = ρ := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change (ρ.subtypeCongr τ) i = (ρ i).val
  exact Equiv.Perm.subtypeCongr.left_apply_subtype ρ τ i

theorem complementPermutation_of_subtypeCongr
    (ρ : Equiv.Perm (ActiveVertices B)) (τ : Equiv.Perm (InactiveVertices B))
    (h : SupportCompatible (ρ.subtypeCongr τ) B) : h.complementPermutation = τ := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change (ρ.subtypeCongr τ) i = (τ i).val
  exact Equiv.Perm.subtypeCongr.right_apply_subtype ρ τ i

def ActivePermutationCompatible (ρ : Equiv.Perm (ActiveVertices B)) : Prop :=
  SupportCompatible (ρ.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) B

noncomputable instance ActivePermutationCompatible.decidable
    (ρ : Equiv.Perm (ActiveVertices B)) : Decidable (ActivePermutationCompatible B ρ) :=
  Classical.propDecidable _

abbrev ActiveCyclePermutation := {ρ : Equiv.Perm (ActiveVertices B) // ActivePermutationCompatible B ρ}

noncomputable instance activeCyclePermutationFintype : Fintype (ActiveCyclePermutation B) :=
  Fintype.ofFinite _

theorem assemble_active_cycle_compatible (ρ : ActiveCyclePermutation B)
    (τ : Equiv.Perm (InactiveVertices B)) (hτ : Function.Involutive τ) :
    SupportCompatible (ρ.1.subtypeCongr τ) B := by
  have h0 : SupportCompatible (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) B := ρ.property
  have h := h0.assemble_compatible τ hτ
  rwa [activePermutation_of_subtypeCongr B ρ.1 1 h0] at h

/-- The exact product parameterization needed to collect the inactive matching. -/
def compatiblePermutationEquiv :
    {σ : Equiv.Perm (Fin n) // SupportCompatible σ B} ≃
      ActiveCyclePermutation B ×
        {τ : Equiv.Perm (InactiveVertices B) // Function.Involutive τ} where
  toFun σ := (⟨σ.property.activePermutation, σ.property.erase_inactive⟩,
    ⟨σ.property.complementPermutation, σ.property.complementPermutation_involutive⟩)
  invFun p := ⟨p.1.1.subtypeCongr p.2.1, assemble_active_cycle_compatible B p.1 p.2.1 p.2.property⟩
  left_inv σ := Subtype.ext σ.property.permutation_eq_subtypeCongr
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact activePermutation_of_subtypeCongr B p.1.1 p.2.1
        (assemble_active_cycle_compatible B p.1 p.2.1 p.2.property)
    · apply Subtype.ext
      exact complementPermutation_of_subtypeCongr B p.1.1 p.2.1
        (assemble_active_cycle_compatible B p.1 p.2.1 p.2.property)

end EllipticLaw
