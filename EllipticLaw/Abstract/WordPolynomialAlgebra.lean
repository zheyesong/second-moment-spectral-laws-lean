module

public import EllipticLaw.Section4.ConcreteCircularJointLaw

/-! # Finite noncommutative word polynomials and linear expectations -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev WordPolynomial (α : Type*) := List (ℂ × List α)

def wordEval {α A : Type*} [Monoid A] (g : α → A) (W : List α) : A := (W.map g).prod

def wordPolynomialEval {α A : Type*} [Ring A] [Algebra ℂ A]
    (g : α → A) (P : WordPolynomial α) : A :=
  (P.map (fun p => p.1 • wordEval g p.2)).sum

def wordPolynomialMul {α : Type*} (P Q : WordPolynomial α) : WordPolynomial α :=
  P.flatMap (fun p => Q.map (fun q => (p.1 * q.1, p.2 ++ q.2)))

def wordPolynomialPow {α : Type*} (P : WordPolynomial α) : ℕ → WordPolynomial α
  | 0 => [(1, [])]
  | k + 1 => wordPolynomialMul (wordPolynomialPow P k) P

variable {α A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

theorem wordEval_append (g : α → A) (W V : List α) :
    wordEval g (W ++ V) = wordEval g W * wordEval g V := by
  simp only [wordEval, List.map_append, List.prod_append]

theorem wordPolynomialEval_append (g : α → A) (P Q : WordPolynomial α) :
    wordPolynomialEval g (P ++ Q) = wordPolynomialEval g P + wordPolynomialEval g Q := by
  simp only [wordPolynomialEval, List.map_append, List.sum_append]

theorem wordPolynomialEval_left_term (g : α → A) (p : ℂ × List α) (Q : WordPolynomial α) :
    wordPolynomialEval g (Q.map (fun q => (p.1 * q.1, p.2 ++ q.2))) =
      (p.1 • wordEval g p.2) * wordPolynomialEval g Q := by
  induction Q with
  | nil => simp [wordPolynomialEval]
  | cons q Q ih =>
    change (p.1 * q.1) • wordEval g (p.2 ++ q.2) +
      wordPolynomialEval g (Q.map (fun q => (p.1 * q.1, p.2 ++ q.2))) = _
    rw [ih, wordEval_append]
    change _ = (p.1 • wordEval g p.2) * (q.1 • wordEval g q.2 + wordPolynomialEval g Q)
    rw [mul_add, smul_mul_smul]

theorem wordPolynomialEval_mul (g : α → A) (P Q : WordPolynomial α) :
    wordPolynomialEval g (wordPolynomialMul P Q) = wordPolynomialEval g P * wordPolynomialEval g Q := by
  induction P with
  | nil => simp [wordPolynomialMul, wordPolynomialEval]
  | cons p P ih =>
    change wordPolynomialEval g (Q.map (fun q => (p.1 * q.1, p.2 ++ q.2)) ++ wordPolynomialMul P Q) = _
    rw [wordPolynomialEval_append, wordPolynomialEval_left_term, ih]
    change _ = (p.1 • wordEval g p.2 + wordPolynomialEval g P) * wordPolynomialEval g Q
    rw [add_mul]

theorem wordPolynomialEval_pow (g : α → A) (P : WordPolynomial α) (k : ℕ) :
    wordPolynomialEval g (wordPolynomialPow P k) = wordPolynomialEval g P ^ k := by
  induction k with
  | zero => simp [wordPolynomialPow, wordPolynomialEval, wordEval]
  | succ k ih => rw [wordPolynomialPow, wordPolynomialEval_mul, ih, pow_succ]

theorem wordPolynomial_expectation_eq (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (g : α → A) (h : α → B) (hWords : ∀ W, φ (wordEval g W) = ψ (wordEval h W))
    (P : WordPolynomial α) : φ (wordPolynomialEval g P) = ψ (wordPolynomialEval h P) := by
  induction P with
  | nil => simp [wordPolynomialEval]
  | cons p P ih =>
    simp only [wordPolynomialEval, List.map_cons, List.sum_cons, map_add, map_smul,
      smul_eq_mul] at ih ⊢
    rw [hWords p.2, ih]

end EllipticLaw.Abstract
