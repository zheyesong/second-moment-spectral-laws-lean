module

public import EllipticLaw.Appendix.SupportIncidence
public import EllipticLaw.Appendix.CompatiblePermutationEquiv
public import EllipticLaw.Appendix.InducedEdges
public import EllipticLaw.Appendix.MatchingSubtype

/-!
# Appendix A.1: the mean on the inactive vertices

Every centered tensor splits into its active random factors and its inactive
means. For a compatible permutation, the latter means are exactly the
permutation mean on the complementary induced profile.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

section Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i))

def activeBlockTensor (f : (i : ι) → E i → ℂ) (B : Finset ι)
    (x : (i : ι) → E i) : ℂ :=
  ∏ i ∈ B, (f i (x i) - ∫ y, f i y ∂μ i)

def inactiveBlockMean (f : (i : ι) → E i → ℂ) (B : Finset ι) : ℂ :=
  ∏ i ∈ Bᶜ, ∫ y, f i y ∂μ i

def activeOnlyBlockFactor (f : (i : ι) → E i → ℂ) (B : Finset ι) (i : ι) (x : E i) : ℂ :=
  if i ∈ B then f i x - ∫ y, f i y ∂μ i else 1

omit [Fintype ι] in
theorem activeOnlyBlockFactor_memLp [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → E i → ℂ) (B : Finset ι) (i : ι) (hf : MemLp (f i) 2 (μ i)) :
    MemLp (activeOnlyBlockFactor μ f B i) 2 (μ i) := by
  unfold activeOnlyBlockFactor
  split_ifs
  · convert hf.sub (memLp_const (∫ y, f i y ∂μ i)) using 1
  · exact memLp_const _

theorem activeBlockTensor_eq_product (f : (i : ι) → E i → ℂ)
    (B : Finset ι) (x : (i : ι) → E i) :
    activeBlockTensor μ f B x = ∏ i, activeOnlyBlockFactor μ f B i (x i) := by
  unfold activeBlockTensor activeOnlyBlockFactor
  exact (Fintype.prod_ite_mem B _).symm

theorem activeBlockTensor_gram_integrable [∀ i, IsProbabilityMeasure (μ i)]
    (f g : (i : ι) → E i → ℂ) (B : Finset ι)
    (hf : ∀ i, MemLp (f i) 2 (μ i)) (hg : ∀ i, MemLp (g i) 2 (μ i)) :
    Integrable (fun x => activeBlockTensor μ f B x * conj (activeBlockTensor μ g B x))
      (Measure.pi μ) := by
  simp_rw [activeBlockTensor_eq_product]
  exact tensor_gram_integrable μ _ _ (fun i => complex_gram_integrable
    (activeOnlyBlockFactor_memLp μ f B i (hf i))
    (activeOnlyBlockFactor_memLp μ g B i (hg i)))

theorem centered_tensor_eq_active_mul_inactive (f : (i : ι) → E i → ℂ)
    (B : Finset ι) (x : (i : ι) → E i) :
    (∏ i, centeredBlockFactor μ f B i (x i)) =
      activeBlockTensor μ f B x * inactiveBlockMean μ f B := by
  unfold centeredBlockFactor activeBlockTensor inactiveBlockMean
  rw [Finset.prod_ite]
  have hB : Finset.univ.filter (fun i => i ∈ B) = B := by ext i; simp
  have hc : Finset.univ.filter (fun i => i ∉ B) = Bᶜ := by ext i; simp
  rw [hB, hc]

theorem inactiveBlockMean_eq_prod_ite (f : (i : ι) → E i → ℂ) (B : Finset ι) :
    inactiveBlockMean μ f B = ∏ i, if i ∈ B then 1 else ∫ y, f i y ∂μ i := by
  unfold inactiveBlockMean
  simp only [Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1
  ext i
  simp

end Tensor

variable {n : ℕ}

theorem SupportCompatible.inactive_diagonal_mean (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) (i : Fin n) :
    (if Sum.inl i ∈ B then (1 : ℂ) else
      ∫ x, diagonalFactor D (S i i) z (decide (σ i = i)) x ∂D.law) =
      if i ∉ supportVertices B then (if σ i = i then z else 1) else 1 := by
  rw [diagonalFactor_integral]
  by_cases hi : i ∈ supportVertices B <;> by_cases hs : σ i = i
  · have hb := (hB.diagonal_active_iff i).mpr ⟨hs, hi⟩
    simp [hi, hb]
  · have hb : Sum.inl i ∉ B := fun h => hs (hB.1 i h)
    simp [hi, hs, hb]
  · have hb : Sum.inl i ∉ B := fun h => hi (diagonal_mem_supportVertices h)
    simp [hi, hs, hb]
  · have hb : Sum.inl i ∉ B := fun h => hi (diagonal_mem_supportVertices h)
    simp [hi, hs, hb]

theorem SupportCompatible.inactive_pair_mean (P : PairLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) (e : UpperEdge n) :
    (if Sum.inr e ∈ B then (1 : ℂ) else
      ∫ x, pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
        (decide (σ e.1.1 = e.1.2)) x ∂P.law) =
      if e.1.1 ∉ supportVertices B ∧ e.1.2 ∉ supportVertices B then
        (if σ e.1.1 = e.1.2 then (S e.1.1 e.1.2 : ℂ) * P.tau else 1) else 1 := by
  rw [pairFactor_integral P (hS _ _)]
  by_cases he : Sum.inr e ∈ B
  · have hi := pair_fst_mem_supportVertices he
    simp [he, hi]
  · have hiff := (hB.2 e).2 he
    by_cases hl : σ e.1.1 = e.1.2
    · have hu := hiff.mpr hl
      have hi := hB.inactive_transposition_not_active e he hl hu
      simp [he, hl, hu, hi.1, hi.2]
    · have hu : σ e.1.2 ≠ e.1.1 := fun h => hl (hiff.mp h)
      simp [he, hl, hu]

theorem SupportCompatible.complementPermutation_eq_iff
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B)
    (i j : InactiveVertices B) : hB.complementPermutation i = j ↔ σ i.val = j.val :=
  Subtype.ext_iff

theorem SupportCompatible.inactive_diagonal_product (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    (∏ i : Fin n, if Sum.inl i ∈ B then (1 : ℂ) else
      ∫ x, diagonalFactor D (S i i) z (decide (σ i = i)) x ∂D.law) =
      ∏ i : InactiveVertices B, if hB.complementPermutation i = i then z else 1 := by
  classical
  simp_rw [hB.inactive_diagonal_mean D S z]
  rw [← Finset.prod_filter]
  calc
    _ = ∏ i : InactiveVertices B, if σ i.val = i.val then z else 1 :=
      Finset.prod_subtype _ (by simp) _
    _ = _ := by simp_rw [hB.complementPermutation_eq_iff]

theorem SupportCompatible.inactive_pair_product (P : PairLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {σ : Equiv.Perm (Fin n)}
    {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    (∏ e : UpperEdge n, if Sum.inr e ∈ B then (1 : ℂ) else
      ∫ x, pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
        (decide (σ e.1.1 = e.1.2)) x ∂P.law) =
      ∏ e : OrderedEdge (InactiveVertices B),
        if hB.complementPermutation e.1.1 = e.1.2 then
          (S e.1.1 e.1.2 : ℂ) * P.tau else 1 := by
  classical
  simp_rw [hB.inactive_pair_mean P S hS]
  rw [prod_induced_ordered_edges (fun i : Fin n => i ∉ supportVertices B)
    (fun e : OrderedEdge (Fin n) =>
      if σ e.1.1 = e.1.2 then (S e.1.1 e.1.2 : ℂ) * P.tau else 1)]
  simp_rw [hB.complementPermutation_eq_iff]
  rfl

/-- Every nonconstant inactive mean factor lies entirely on the complement. -/
theorem SupportCompatible.inactiveBlockMean_eq_permutationMean (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hB : SupportCompatible σ B) :
    inactiveBlockMean (matrixBlockMeasure P D n) (matrixBlockFactor P D S z σ) B =
      permutationMean P (fun i j : InactiveVertices B => S i j) z hB.complementPermutation := by
  rw [inactiveBlockMean_eq_prod_ite, Fintype.prod_sum_type]
  change (∏ i : Fin n, if Sum.inl i ∈ B then (1 : ℂ) else
      ∫ x, diagonalFactor D (S i i) z (decide (σ i = i)) x ∂D.law) *
    (∏ e : UpperEdge n, if Sum.inr e ∈ B then (1 : ℂ) else
      ∫ x, pairFactor P (S e.1.1 e.1.2) (decide (σ e.1.2 = e.1.1))
        (decide (σ e.1.1 = e.1.2)) x ∂P.law) = _
  rw [hB.inactive_diagonal_product D S z, hB.inactive_pair_product P S hS]
  convert! (permutationMean_of_involutive P (fun i j : InactiveVertices B => S i j)
    z hB.complementPermutation hB.complementPermutation_involutive).symm using 1
  congr!

theorem inactive_involution_sum_eq_matchingPolynomial (P : PairLaw)
    (S : Profile (Fin n)) (z : ℂ) (B : Finset (MatrixBlockIndex n)) :
    (∑ τ : {τ : Equiv.Perm (InactiveVertices B) // Function.Involutive τ},
      (((Equiv.Perm.sign τ.1 : ℤ) : ℂ) *
        permutationMean P (fun i j : InactiveVertices B => S i j) z τ.1)) =
      (matchingPolynomial S P.tau (supportVertices B)ᶜ).eval z := by
  classical
  have h := involution_sum_eq_matchingPolynomial P (fun i j : InactiveVertices B => S i j) z
  convert! h.trans (congrArg (Polynomial.eval z)
    (matchingPolynomial_subtype_compl S P.tau (supportVertices B))) using 1
  congr!

end EllipticLaw
