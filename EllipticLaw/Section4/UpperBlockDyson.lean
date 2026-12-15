module

public import EllipticLaw.Section4.DirectSumDyson

/-! # Block upper triangular reduction from balanced trials, without Green limits -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def upperBlockProfile (A : Profile ι) (C : ι → κ → ℝ) (B : Profile κ) : Profile (ι ⊕ κ) :=
  fun i j => match i, j with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inl i, Sum.inr j => C i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

theorem upperBlockProfile_nonneg {A : Profile ι} {B : Profile κ} {C : ι → κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ upperBlockProfile A C B i j := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hC i j
  · exact le_rfl
  · exact hB i j

theorem admissible_upperBlock_cross_zero {A : Profile ι} {B : Profile κ} {C : ι → κ → ℝ}
    {x : Profile (ι ⊕ κ)} (hx : AdmissibleEdgeProfile (upperBlockProfile A C B) x) (i : ι) (j : κ) :
    x (Sum.inl i) (Sum.inr j) = 0 := by
  have hLower (j : κ) (i : ι) : x (Sum.inr j) (Sum.inl i) = 0 := hx.supported _ _ rfl
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i : ι => fun _ => hx.balanced (Sum.inl i))
  simp only [Fintype.sum_sum_type] at hh
  simp_rw [hLower] at hh
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero] at hh
  have hComm : (∑ i : ι, ∑ k : ι, x (Sum.inl i) (Sum.inl k)) =
      ∑ i : ι, ∑ k : ι, x (Sum.inl k) (Sum.inl i) := Finset.sum_comm
  have hZero : (∑ i : ι, ∑ j : κ, x (Sum.inl i) (Sum.inr j)) = 0 := by linarith
  have h₁ := Finset.single_le_sum (s := Finset.univ) (fun k _ => hx.nonneg (Sum.inl i) (Sum.inr k)) (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun k : ι => ∑ l : κ, x (Sum.inl k) (Sum.inr l))
    (fun k _ => Finset.sum_nonneg (fun l _ => hx.nonneg (Sum.inl k) (Sum.inr l))) (Finset.mem_univ i)
  exact le_antisymm (h₁.trans (h₂.trans_eq hZero)) (hx.nonneg _ _)

theorem admissible_upperBlock_iff_sumProfile (A : Profile ι) (C : ι → κ → ℝ) (B : Profile κ)
    (x : Profile (ι ⊕ κ)) :
    AdmissibleEdgeProfile (upperBlockProfile A C B) x ↔ AdmissibleEdgeProfile (sumProfile A B) x := by
  constructor
  · intro hx
    refine { hx with supported := ?_ }
    rintro (i | i) (j | j) hij
    · exact hx.supported _ _ hij
    · exact admissible_upperBlock_cross_zero hx i j
    · exact hx.supported _ _ rfl
    · exact hx.supported _ _ hij
  · intro hx
    refine { hx with supported := ?_ }
    rintro (i | i) (j | j) hij
    · exact hx.supported _ _ hij
    · exact hx.supported _ _ rfl
    · exact hx.supported _ _ rfl
    · exact hx.supported _ _ hij

theorem edgeVariationalFunctional_upperBlock_eq_sum {A : Profile ι} {B : Profile κ} {C : ι → κ → ℝ}
    {x : Profile (ι ⊕ κ)} (hx : AdmissibleEdgeProfile (upperBlockProfile A C B) x) (q : ι ⊕ κ → ℝ) :
    edgeVariationalFunctional (upperBlockProfile A C B) q x = edgeVariationalFunctional (sumProfile A B) q x := by
  have hEntry (i j : ι ⊕ κ) : x i j * Real.log (upperBlockProfile A C B i j) = x i j * Real.log (sumProfile A B i j) := by
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rw [admissible_upperBlock_cross_zero hx i j, zero_mul, zero_mul]
    · rfl
    · rfl
  unfold edgeVariationalFunctional
  rw [show (∑ i, ∑ j, x i j * Real.log (upperBlockProfile A C B i j)) =
      ∑ i, ∑ j, x i j * Real.log (sumProfile A B i j) by simp_rw [hEntry]]

theorem zeroHeightDysonPotential_upperBlock_reduce (A : Profile ι) (C : ι → κ → ℝ) (B : Profile κ)
    (q : ι ⊕ κ → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j) (hB : ∀ i j, 0 ≤ B i j)
    (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential (upperBlockProfile A C B) q (upperBlockProfile_nonneg hA hC hB) hq =
      zeroHeightDysonPotential (sumProfile A B) q (sumProfile_nonneg hA hB) hq := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer (upperBlockProfile A C B) q
      (upperBlockProfile_nonneg hA hC hB) hq
    rw [← he, edgeVariationalFunctional_upperBlock_eq_sum hx q]
    exact zeroHeightDysonPotential_variational_upper (sumProfile_nonneg hA hB) hq
      ((admissible_upperBlock_iff_sumProfile A C B x).mp hx)
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer (sumProfile A B) q (sumProfile_nonneg hA hB) hq
    have hxU := (admissible_upperBlock_iff_sumProfile A C B x).mpr hx
    rw [← he, ← edgeVariationalFunctional_upperBlock_eq_sum hxU q]
    exact zeroHeightDysonPotential_variational_upper (upperBlockProfile_nonneg hA hC hB) hq hxU

theorem zeroHeightDysonPotential_upperBlock_sum (A : Profile ι) (C : ι → κ → ℝ) (B : Profile κ)
    (q : ι → ℝ) (r : κ → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j)
    (hB : ∀ i j, 0 ≤ B i j) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i) :
    zeroHeightDysonPotential (upperBlockProfile A C B) (Sum.elim q r) (upperBlockProfile_nonneg hA hC hB) (Sum.rec hq hr) =
      zeroHeightDysonPotential A q hA hq + zeroHeightDysonPotential B r hB hr := by
  rw [zeroHeightDysonPotential_upperBlock_reduce A C B (Sum.elim q r) hA hC hB (Sum.rec hq hr),
    zeroHeightDysonPotential_directSum A B q r hA hB hq hr]

end EllipticLaw.Section4
