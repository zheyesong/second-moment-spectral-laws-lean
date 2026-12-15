module

public import EllipticLaw.Section4.SimilarityDysonPotential

/-! # Direct sums of finite Dyson solutions and zero-height potentials -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def sumProfile (A : Profile ι) (B : Profile κ) : Profile (ι ⊕ κ) :=
  fun i j => match i, j with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

theorem sumProfile_nonneg {A : Profile ι} {B : Profile κ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) : ∀ i j, 0 ≤ sumProfile A B i j := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact le_rfl
  · exact le_rfl
  · exact hB i j

def PositiveDysonSolution.directSum {A : Profile ι} {B : Profile κ} {q : ι → ℝ} {r : κ → ℝ} {η : ℝ}
    (D : PositiveDysonSolution A q η) (E : PositiveDysonSolution B r η) :
    PositiveDysonSolution (sumProfile A B) (Sum.elim q r) η where
  u := Sum.elim D.u E.u
  v := Sum.elim D.v E.v
  u_pos := by rintro (i | i); exact D.u_pos i; exact E.u_pos i
  v_pos := by rintro (i | i); exact D.v_pos i; exact E.v_pos i
  u_eq := by
    rintro (i | i)
    · simpa only [dysonL, dysonG, Fintype.sum_sum_type, sumProfile, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero] using! D.u_eq i
    · simpa only [dysonL, dysonG, Fintype.sum_sum_type, sumProfile, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, zero_add] using! E.u_eq i
  v_eq := by
    rintro (i | i)
    · simpa only [dysonL, dysonG, Fintype.sum_sum_type, sumProfile, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero] using! D.v_eq i
    · simpa only [dysonL, dysonG, Fintype.sum_sum_type, sumProfile, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, zero_add] using! E.v_eq i

theorem PositiveDysonSolution.directSum_potential {A : Profile ι} {B : Profile κ}
    {q : ι → ℝ} {r : κ → ℝ} {η : ℝ}
    (D : PositiveDysonSolution A q η) (E : PositiveDysonSolution B r η) :
    (D.directSum E).finitePotential = D.finitePotential + E.finitePotential := by
  simp only [PositiveDysonSolution.finitePotential, PositiveDysonSolution.denominator,
    PositiveDysonSolution.directSum, dysonL, dysonG, Fintype.sum_sum_type, sumProfile,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

theorem finiteDysonPotential_directSum (A : Profile ι) (B : Profile κ) (q : ι → ℝ) (r : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    {η : ℝ} (hη : 0 < η) :
    finiteDysonPotential (sumProfile A B) (Sum.elim q r) (sumProfile_nonneg hA hB)
      (Sum.rec hq hr) hη = finiteDysonPotential A q hA hq hη + finiteDysonPotential B r hB hr hη := by
  let D := canonicalPositiveDysonSolution A q hA hq hη
  let E := canonicalPositiveDysonSolution B r hB hr hη
  rw [finiteDysonPotential_eq _ _ (sumProfile_nonneg hA hB) (Sum.rec hq hr) hη (D.directSum E),
    PositiveDysonSolution.directSum_potential]
  rfl

theorem zeroHeightDysonPotential_directSum (A : Profile ι) (B : Profile κ) (q : ι → ℝ) (r : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i) :
    zeroHeightDysonPotential (sumProfile A B) (Sum.elim q r) (sumProfile_nonneg hA hB) (Sum.rec hq hr) =
      zeroHeightDysonPotential A q hA hq + zeroHeightDysonPotential B r hB hr := by
  let η := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)
  have hη (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hZero : Tendsto η atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := finiteDysonPotential_tendsto_zeroHeight (sumProfile A B) (Sum.elim q r)
    (sumProfile_nonneg hA hB) (Sum.rec hq hr) η hη hZero
  have h₂ := (finiteDysonPotential_tendsto_zeroHeight A q hA hq η hη hZero).add
    (finiteDysonPotential_tendsto_zeroHeight B r hB hr η hη hZero)
  have he (n : ℕ) := finiteDysonPotential_directSum A B q r hA hB (fun i => (hq i).le) (fun i => (hr i).le) (hη n)
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall (fun n => (he n).symm)))

end EllipticLaw.Section4
