module

public import EllipticLaw.Appendix.PairMoments

/-!
# Appendix A.1: factoring permutation terms by unordered pairs

The two reindexing equivalences below record which unordered pair supplies the
upper or lower entry selected by a permutation. They are used to rewrite the
Leibniz expansion as a finite sum of products of independent block factors.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def upperSelectionEquiv (σ : Equiv.Perm ι) :
    {i : ι // σ i < i} ≃
      {e : OrderedEdge ι // σ e.1.2 = e.1.1} where
  toFun i := ⟨⟨(σ i, i), i.property⟩, rfl⟩
  invFun e := ⟨e.1.1.2, by rw [e.property]; exact e.1.property⟩
  left_inv i := by apply Subtype.ext; rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext e.property rfl

def lowerSelectionEquiv (σ : Equiv.Perm ι) :
    {i : ι // i < σ i} ≃
      {e : OrderedEdge ι // σ e.1.1 = e.1.2} where
  toFun i := ⟨⟨(i, σ i), i.property⟩, rfl⟩
  invFun e := ⟨e.1.1.1, by rw [e.property]; exact e.1.property⟩
  left_inv i := by apply Subtype.ext; rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl e.property

theorem prod_upper_selection {M : Type*} [CommMonoid M]
    (σ : Equiv.Perm ι) (f : OrderedEdge ι → M) :
    (∏ i, if h : σ i < i then f ⟨(σ i, i), h⟩ else 1) =
      ∏ e : OrderedEdge ι, if σ e.1.2 = e.1.1 then f e else 1 := by
  have hl : (∏ i, if h : σ i < i then f ⟨(σ i, i), h⟩ else 1) =
      ∏ i : {i : ι // σ i < i}, f ⟨(σ i, i), i.property⟩ := by
    simp only [Fintype.prod_dite, Finset.prod_const_one, mul_one]
  have hr : (∏ e : OrderedEdge ι, if σ e.1.2 = e.1.1 then f e else 1) =
      ∏ e : {e : OrderedEdge ι // σ e.1.2 = e.1.1}, f e := by
    simp only [← Finset.prod_filter]
    exact Finset.prod_subtype _ (by simp) f
  rw [hl, hr]
  exact (upperSelectionEquiv σ).prod_comp (fun e => f e.1)

theorem prod_lower_selection {M : Type*} [CommMonoid M]
    (σ : Equiv.Perm ι) (f : OrderedEdge ι → M) :
    (∏ i, if h : i < σ i then f ⟨(i, σ i), h⟩ else 1) =
      ∏ e : OrderedEdge ι, if σ e.1.1 = e.1.2 then f e else 1 := by
  have hl : (∏ i, if h : i < σ i then f ⟨(i, σ i), h⟩ else 1) =
      ∏ i : {i : ι // i < σ i}, f ⟨(i, σ i), i.property⟩ := by
    simp only [Fintype.prod_dite, Finset.prod_const_one, mul_one]
  have hr : (∏ e : OrderedEdge ι, if σ e.1.1 = e.1.2 then f e else 1) =
      ∏ e : {e : OrderedEdge ι // σ e.1.1 = e.1.2}, f e := by
    simp only [← Finset.prod_filter]
    exact Finset.prod_subtype _ (by simp) f
  rw [hl, hr]
  exact (lowerSelectionEquiv σ).prod_comp (fun e => f e.1)

/-- A permutation term expressed as one factor per independent diagonal label
and unordered pair. -/
def permutationTensor (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (z : ℂ) (σ : Equiv.Perm (Fin n)) (ω : SampleSpace P D n) : ℂ :=
  (∏ i, diagonalFactor D (S i i) z (decide (σ i = i)) (ω.1 i)) *
    ∏ e : UpperEdge n, pairFactor P (S e.1.1 e.1.2)
      (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2)) (ω.2 e)

/-- Splitting one selected entry into its diagonal, upper, and lower cases. -/
theorem shifted_entry_factor (P : PairLaw) (D : DiagonalLaw) (S : Profile (Fin n))
    (hsym : ∀ i j, S i j = S j i) (z : ℂ) (ω : SampleSpace P D n) (r c : Fin n) :
    (Matrix.scalar (Fin n) z - reciprocalMatrix P D S ω) r c =
      (if r = c then z - (Real.sqrt (S c c) : ℂ) * D.label (ω.1 c) else 1) *
      (if h : r < c then -(Real.sqrt (S r c) : ℂ) * P.U (ω.2 ⟨(r, c), h⟩) else 1) *
      (if h : c < r then -(Real.sqrt (S c r) : ℂ) * P.V (ω.2 ⟨(c, r), h⟩) else 1) := by
  by_cases heq : r = c
  · subst r
    simp [Matrix.scalar, reciprocalMatrix]
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · simp [Matrix.scalar, reciprocalMatrix, heq, hlt,
        not_lt_of_ge hlt.le]
    · simp [Matrix.scalar, reciprocalMatrix, heq, hgt,
        not_lt_of_ge hgt.le, hsym r c]

/-- Exact block factorization of every term of the Leibniz determinant sum. -/
theorem permutation_product_eq_tensor (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (σ : Equiv.Perm (Fin n)) (ω : SampleSpace P D n) :
    (∏ i, (Matrix.scalar (Fin n) z - reciprocalMatrix P D S ω) (σ i) i) =
      permutationTensor P D S z σ ω := by
  calc
    _ = ∏ i,
        (if σ i = i then z - (Real.sqrt (S i i) : ℂ) * D.label (ω.1 i) else 1) *
        (if h : σ i < i then -(Real.sqrt (S (σ i) i) : ℂ) *
          P.U (ω.2 ⟨(σ i, i), h⟩) else 1) *
        (if h : i < σ i then -(Real.sqrt (S i (σ i)) : ℂ) *
          P.V (ω.2 ⟨(i, σ i), h⟩) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      exact shifted_entry_factor P D S hsym z ω (σ i) i
    _ = (∏ i, if σ i = i then z - (Real.sqrt (S i i) : ℂ) * D.label (ω.1 i) else 1) *
        (∏ i, if h : σ i < i then -(Real.sqrt (S (σ i) i) : ℂ) *
          P.U (ω.2 ⟨(σ i, i), h⟩) else 1) *
        (∏ i, if h : i < σ i then -(Real.sqrt (S i (σ i)) : ℂ) *
          P.V (ω.2 ⟨(i, σ i), h⟩) else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = (∏ i, if σ i = i then z - (Real.sqrt (S i i) : ℂ) * D.label (ω.1 i) else 1) *
        (∏ e : UpperEdge n, if σ e.1.2 = e.1.1 then
          -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.U (ω.2 e) else 1) *
        (∏ e : UpperEdge n, if σ e.1.1 = e.1.2 then
          -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.V (ω.2 e) else 1) := by
      rw [prod_upper_selection σ (fun e =>
        -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.U (ω.2 e)),
        prod_lower_selection σ (fun e =>
        -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.V (ω.2 e))]
    _ = _ := by
      have hdiag : (∏ i, if σ i = i then
          z - (Real.sqrt (S i i) : ℂ) * D.label (ω.1 i) else 1) =
          ∏ i, diagonalFactor D (S i i) z (decide (σ i = i)) (ω.1 i) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : σ i = i <;> simp [diagonalFactor, hi]
      have hpairs :
          (∏ e : UpperEdge n, if σ e.1.2 = e.1.1 then
            -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.U (ω.2 e) else 1) *
          (∏ e : UpperEdge n, if σ e.1.1 = e.1.2 then
            -(Real.sqrt (S e.1.1 e.1.2) : ℂ) * P.V (ω.2 e) else 1) =
          ∏ e : UpperEdge n, pairFactor P (S e.1.1 e.1.2)
            (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2)) (ω.2 e) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;>
          simp [pairFactor, hu, hl]
      unfold permutationTensor
      rw [mul_assoc, hdiag, hpairs]

/-- The actual determinant is now a finite sum of independent-block tensors. -/
theorem determinant_eq_tensor_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (ω : SampleSpace P D n) :
    characteristicDeterminant (reciprocalMatrix P D S ω) z =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        permutationTensor P D S z σ ω := by
  rw [characteristicDeterminant, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [permutation_product_eq_tensor P D S hsym]

end EllipticLaw
