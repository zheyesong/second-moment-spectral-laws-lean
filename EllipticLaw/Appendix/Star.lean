module

public import EllipticLaw.Basic

/-!
# Appendix A.3: why a determinant is quadratic on one star

This proves an actual polynomial degree bound along every affine replacement of
the variables belonging to one star. The coefficient-scale comparisons and
probabilistic assertions of Lemma A.2 are proved in the StarPaperScale and
HeterogeneousStarSmallBall modules.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The pair `{i,j}` belongs to its smaller endpoint; diagonals belong to themselves. -/
def starOwner (i j : ι) : ι := min i j

def starSites (a : ι) (σ : Equiv.Perm ι) : Finset ι :=
  Finset.univ.filter (fun i => starOwner (σ i) i = a)

theorem starSites_subset (a : ι) (σ : Equiv.Perm ι) :
    starSites a σ ⊆ {a, σ.symm a} := by
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  have hmin : σ i = a ∨ i = a := by
    unfold starOwner at h
    rcases le_total (σ i) i with hle | hle
    · exact Or.inl (by simpa [min_eq_left hle] using h)
    · exact Or.inr (by simpa [min_eq_right hle] using h)
  rcases hmin with h | h
  · have hi : i = σ.symm a := by simpa using congrArg σ.symm h
    simp [hi]
  · simp [h]

/-- No permutation can choose more than two entries belonging to one star. -/
theorem starSites_card_le_two (a : ι) (σ : Equiv.Perm ι) : (starSites a σ).card ≤ 2 := by
  apply (Finset.card_le_card (starSites_subset a σ)).trans
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- An arbitrary affine variation on one star; all exterior entries are fixed. -/
def starPencil (A B : Matrix ι ι ℂ) (a : ι) : Matrix ι ι (Polynomial ℂ) :=
  fun i j => if starOwner i j = a then C (A i j) + X * C (B i j) else C (A i j)

omit [Fintype ι] in
theorem starPencil_entry_degree (A B : Matrix ι ι ℂ) (a i j : ι) :
    (starPencil A B a i j).natDegree ≤ if starOwner i j = a then 1 else 0 := by
  unfold starPencil
  split_ifs
  · apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  · simp

/-- The precise algebraic reason that the conditional determinant is quadratic. -/
theorem star_determinant_degree_le_two (A B : Matrix ι ι ℂ) (a : ι) :
    (Matrix.det (starPencil A B a)).natDegree ≤ 2 := by
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_intCast, zero_add]
  calc
    (∏ i, starPencil A B a (σ i) i).natDegree
        ≤ ∑ i, (starPencil A B a (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : ι, if starOwner (σ i) i = a then 1 else 0 :=
      Finset.sum_le_sum (fun i _ => starPencil_entry_degree A B a (σ i) i)
    _ = (starSites a σ).card := by simp [starSites]
    _ ≤ 2 := starSites_card_le_two a σ

/-- The formal polynomial specializes to the determinant of the varied matrix. -/
theorem eval_star_determinant (A B : Matrix ι ι ℂ) (a : ι) (t : ℂ) :
    (Matrix.det (starPencil A B a)).eval t =
      Matrix.det (fun i j => if starOwner i j = a then A i j + t * B i j else A i j) := by
  change (Polynomial.evalRingHom t) (Matrix.det (starPencil A B a)) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t (starPencil A B a i j) = _
  unfold starPencil
  split_ifs <;> simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

end EllipticLaw
