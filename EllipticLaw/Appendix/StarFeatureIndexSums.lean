module

public import EllipticLaw.Appendix.StarPolynomialSpace

/-! # Appendix A.3: explicit summation over restricted-star features -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {d d0 : ℕ}

abbrev StarFeatureSumIndex (ι : Type*) [Fintype ι] [LinearOrder ι] (d d0 : ℕ) :=
  Unit ⊕ (Fin d0 ⊕ ((ι × Fin d) ⊕ (ι ⊕ (OrderedEdge ι × Fin d × Fin d))))

def starFeatureIndexEquiv : StarFeatureIndex ι d d0 ≃ StarFeatureSumIndex ι d d0 where
  toFun f := match f with
    | .constant => .inl ()
    | .diagonal i => .inr (.inl i)
    | .linear j i => .inr (.inr (.inl (j, i)))
    | .within j => .inr (.inr (.inr (.inl j)))
    | .cross e i k => .inr (.inr (.inr (.inr (e, i, k))))
  invFun f := match f with
    | .inl _ => .constant
    | .inr (.inl i) => .diagonal i
    | .inr (.inr (.inl (j, i))) => .linear j i
    | .inr (.inr (.inr (.inl j))) => .within j
    | .inr (.inr (.inr (.inr (e, i, k)))) => .cross e i k
  left_inv f := by cases f <;> rfl
  right_inv f := by
    rcases f with u | i | ji | j | eik
    · cases u; rfl
    · rfl
    · rcases ji with ⟨j, i⟩; rfl
    · rfl
    · rcases eik with ⟨e, i, k⟩; rfl

theorem sum_starFeatureIndex {R : Type*} [AddCommMonoid R] (F : StarFeatureIndex ι d d0 → R) :
    (∑ f, F f) = F .constant + ((∑ i, F (.diagonal i)) +
      ((∑ j, ∑ i, F (.linear j i)) + ((∑ j, F (.within j)) +
      ∑ e, ∑ i, ∑ k, F (.cross e i k)))) := by
  rw [← (starFeatureIndexEquiv (ι := ι) (d := d) (d0 := d0)).symm.sum_comp F]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  rfl

end EllipticLaw
