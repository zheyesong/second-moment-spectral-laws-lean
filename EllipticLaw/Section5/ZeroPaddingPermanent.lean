module

public import EllipticLaw.Section5.IsolatedComplementPermanent
public import EllipticLaw.Section5.CyclePressureApproximation

/-! # Exact permanent factorization after adjoining zero-profile coordinates -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def zeroPaddedProfile (S : Profile ι) : Profile (ι ⊕ κ)
  | Sum.inl i, Sum.inl j => S i j
  | _, _ => 0

def inlActiveSet : Finset (ι ⊕ κ) := Finset.univ.image Sum.inl

def inlActiveEquiv : ι ≃ ↥(inlActiveSet (ι := ι) (κ := κ)) :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i, by
      simp only [inlActiveSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun p => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp p.property
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem inlActiveEquiv_val (i : ι) :
    (inlActiveEquiv (κ := κ) i).val = Sum.inl i := rfl

theorem permanent_zeroPadded_activity (S : Profile ι) (q : ℝ) :
    Matrix.permanent (activityMatrix (zeroPaddedProfile (κ := κ) S) (fun _ => q)) =
      Matrix.permanent (activityMatrix S (fun _ => q)) * q ^ Fintype.card κ := by
  classical
  let A := activityMatrix (zeroPaddedProfile (κ := κ) S) (fun _ => q)
  let I := inlActiveSet (ι := ι) (κ := κ)
  have hZero : ∀ i ∉ I, ∀ j, j ≠ i → A j i = 0 := by
    intro i hi j hji
    cases i with
    | inl a => exact False.elim (hi (by simp [I, inlActiveSet]))
    | inr b => cases j <;> simp [A, activityMatrix, zeroPaddedProfile, Matrix.diagonal_apply, hji]
  have hInd : Matrix.permanent (fun i j : ↥I => A i.val j.val) =
      Matrix.permanent (activityMatrix S (fun _ => q)) := by
    rw [← permanent_reindex_equiv (fun i j : ↥I => A i.val j.val) inlActiveEquiv]
    congr 1
    funext i j
    change A (Sum.inl i) (Sum.inl j) = activityMatrix S (fun _ => q) i j
    simp only [A, activityMatrix,
      Matrix.add_apply, zeroPaddedProfile, Matrix.diagonal_apply, Sum.inl.injEq]
  have hDiag (i : ι ⊕ κ) (hi : i ∈ Iᶜ) : A i i = q := by
    cases i with
    | inl a => exact False.elim ((Finset.mem_compl.mp hi) (by simp [I, inlActiveSet]))
    | inr b => simp [A, activityMatrix, zeroPaddedProfile]
  have hCard : I.card = Fintype.card ι := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr inlActiveEquiv).symm
  rw [permanent_isolated_complement A I hZero, hInd,
    Finset.prod_congr rfl hDiag, Finset.prod_const, Finset.card_compl, hCard,
    Fintype.card_sum, Nat.add_sub_cancel_left]

end EllipticLaw.Section5
