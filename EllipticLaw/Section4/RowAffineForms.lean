module

public import EllipticLaw.Section4.GeneralAffineRowReplacement

/-! # Algebra of complex affine forms in a finite row -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def IsAffineRowForm {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℂ) : Prop :=
  ∃ a : ℂ, ∃ b : ι → ℂ, ∀ y, F y = a + rowLinearForm b y

def IsAffineInRows {κ ι : Type*} [DecidableEq κ] [Fintype ι] (F : (κ → ι → ℂ) → ℂ) : Prop :=
  ∀ r x, IsAffineRowForm (fun y => F (Function.update x r y))

theorem coordinate_isAffineRowForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a d : ℂ) (j : ι) : IsAffineRowForm (fun y : ι → ℂ => a + d * y j) := by
  refine ⟨a, Pi.single j d, ?_⟩
  intro y
  simp [rowLinearForm, Pi.single_apply, Finset.sum_ite_eq']

theorem IsAffineRowForm.const_mul {ι : Type*} [Fintype ι] {F : (ι → ℂ) → ℂ}
    (hF : IsAffineRowForm F) (c : ℂ) : IsAffineRowForm (fun y => c * F y) := by
  obtain ⟨a, b, hb⟩ := hF
  refine ⟨c * a, fun j => c * b j, fun y => ?_⟩
  change c * F y = c * a + rowLinearForm (fun j => c * b j) y
  rw [hb, mul_add]
  congr 1
  simp only [rowLinearForm, Finset.mul_sum, mul_assoc]

theorem IsAffineRowForm.sum {κ ι : Type*} [Fintype κ] [Fintype ι]
    (F : κ → (ι → ℂ) → ℂ) (hF : ∀ k, IsAffineRowForm (F k)) :
    IsAffineRowForm (fun y => ∑ k, F k y) := by
  classical
  choose a b hab using hF
  refine ⟨∑ k, a k, fun j => ∑ k, b k j, fun y => ?_⟩
  simp_rw [hab]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [rowLinearForm, Finset.sum_mul]
  exact Finset.sum_comm

end EllipticLaw.Section4
