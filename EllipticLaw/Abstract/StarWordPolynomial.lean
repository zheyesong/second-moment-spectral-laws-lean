module

public import EllipticLaw.Abstract.WordPolynomialAlgebra

/-! # Adjoints of formal word polynomials -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def wordPolynomialStar {α : Type*} (σ : α → α) (P : WordPolynomial α) : WordPolynomial α :=
  P.map (fun p => (star p.1, p.2.reverse.map σ))

variable {α A : Type*} [CStarAlgebra A]

theorem wordEval_star (g : α → A) (σ : α → α) (hσ : ∀ a, g (σ a) = star (g a)) (W : List α) :
    wordEval g (W.reverse.map σ) = star (wordEval g W) := by
  induction W with
  | nil => simp [wordEval]
  | cons a W ih =>
    change wordEval g ((a :: W).reverse.map σ) = star (g a * wordEval g W)
    rw [List.reverse_cons, List.map_append]
    change wordEval g (W.reverse.map σ ++ [σ a]) = _
    rw [wordEval_append, ih]
    simp only [wordEval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, hσ, star_mul]

theorem wordPolynomialEval_star (g : α → A) (σ : α → α)
    (hσ : ∀ a, g (σ a) = star (g a)) (P : WordPolynomial α) :
    wordPolynomialEval g (wordPolynomialStar σ P) = star (wordPolynomialEval g P) := by
  induction P with
  | nil => simp [wordPolynomialStar, wordPolynomialEval]
  | cons p P ih =>
    change (star p.1) • wordEval g (p.2.reverse.map σ) +
      wordPolynomialEval g (wordPolynomialStar σ P) = star (p.1 • wordEval g p.2 + wordPolynomialEval g P)
    rw [wordEval_star g σ hσ, ih, star_add, star_smul]

theorem wordPolynomialEval_flatMap {β : Type*} (g : α → A) (L : List β)
    (P : β → WordPolynomial α) :
    wordPolynomialEval g (L.flatMap P) = (L.map (fun b => wordPolynomialEval g (P b))).sum := by
  induction L with
  | nil => simp [wordPolynomialEval]
  | cons b L ih => simp only [List.flatMap_cons, wordPolynomialEval_append, ih,
      List.map_cons, List.sum_cons]

end EllipticLaw.Abstract
