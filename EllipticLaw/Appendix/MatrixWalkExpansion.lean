module

public import EllipticLaw.Appendix.ProfileBounds
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite walk expansions of matrix powers -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

def reversePathWeight (S : Profile ι) : (n : ℕ) → ι → ι → (Fin n → ι) → ℝ
  | 0, i, j, _ => S j i
  | n + 1, i, j, f => S (f 0) i * reversePathWeight S n (f 0) j (Fin.tail f)

omit [Fintype ι] [DecidableEq ι] in
theorem reversePathWeight_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (n : ℕ) (i j : ι) (f : Fin n → ι) : 0 ≤ reversePathWeight S n i j f := by
  induction n generalizing i j with
  | zero => exact hS j i
  | succ n ih => exact mul_nonneg (hS _ _) (ih _ _ _)

omit [DecidableEq ι] in
theorem sum_fin_function_succ (n : ℕ) (f : (Fin (n + 1) → ι) → ℝ) :
    (∑ g, f g) = ∑ a, ∑ h : Fin n → ι, f (Fin.cons a h) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => ι)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_reversePathWeight (S : Profile ι) (n : ℕ) (i j : ι) :
    (∑ f : Fin n → ι, reversePathWeight S n i j f) = (S ^ (n + 1)) j i := by
  induction n generalizing i j with
  | zero => simp [reversePathWeight]
  | succ n ih =>
    rw [sum_fin_function_succ]
    simp only [reversePathWeight, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih]
    conv_rhs => rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _

def closedWalkWeight (S : Profile ι) (n : ℕ) (g : Fin (n + 1) → ι) : ℝ :=
  reversePathWeight S n (g 0) (g 0) (Fin.tail g)

omit [Fintype ι] [DecidableEq ι] in
theorem closedWalkWeight_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (n : ℕ) (g : Fin (n + 1) → ι) : 0 ≤ closedWalkWeight S n g :=
  reversePathWeight_nonneg S hS _ _ _ _

theorem sum_closedWalkWeight (S : Profile ι) (n : ℕ) :
    (∑ g : Fin (n + 1) → ι, closedWalkWeight S n g) = Matrix.trace (S ^ (n + 1)) := by
  rw [sum_fin_function_succ]
  simp only [closedWalkWeight, Fin.cons_zero, Fin.tail_cons, sum_reversePathWeight]
  rfl

end EllipticLaw
