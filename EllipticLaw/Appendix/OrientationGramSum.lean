module

public import EllipticLaw.Basic

/-!
# Appendix A.1: summing independent forward/backward Gram factors

For one cycle the two orientations contribute `2 + chi + conj chi`.
Independence across cycles makes the full orientation sum a product of these
factors, or `2^r` times the product of `1 + re chi`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem product_ite_by_finset (f g : C → ℂ) (F : Finset C) :
    (∏ c, if c ∈ F then f c else g c) =
      (∏ c ∈ F, f c) * ∏ c ∈ Fᶜ, g c := by
  rw [Finset.prod_ite]
  have hf : Finset.univ.filter (fun c => c ∈ F) = F := by ext c; simp
  have hg : Finset.univ.filter (fun c => c ∉ F) = Fᶜ := by ext c; simp
  rw [hf, hg]

theorem sum_finsets_product_ite (f g : C → ℂ) :
    (∑ F : Finset C, ∏ c, if c ∈ F then f c else g c) = ∏ c, (f c + g c) := by
  simp_rw [product_ite_by_finset]
  exact (Fintype.prod_add f g).symm

def orientationGramFactor (χ : C → ℂ) (F G : Finset C) (c : C) : ℂ :=
  if c ∈ F then (if c ∈ G then 1 else conj (χ c)) else (if c ∈ G then χ c else 1)

theorem orientationGramFactor_sum_right (χ : C → ℂ) (F : Finset C) :
    (∑ G : Finset C, ∏ c, orientationGramFactor χ F G c) =
      ∏ c, if c ∈ F then 1 + conj (χ c) else χ c + 1 := by
  have heq (G : Finset C) (c : C) : orientationGramFactor χ F G c =
      if c ∈ G then (if c ∈ F then 1 else χ c) else (if c ∈ F then conj (χ c) else 1) := by
    unfold orientationGramFactor
    by_cases hf : c ∈ F <;> by_cases hg : c ∈ G <;> simp [hf, hg]
  simp_rw [heq, sum_finsets_product_ite]
  apply Finset.prod_congr rfl
  intro c _
  by_cases hc : c ∈ F <;> simp [hc]

theorem orientationGramFactor_double_sum (χ : C → ℂ) :
    (∑ F : Finset C, ∑ G : Finset C, ∏ c, orientationGramFactor χ F G c) =
      ((2 : ℂ) ^ Fintype.card C) * ∏ c, ((1 + (χ c).re : ℝ) : ℂ) := by
  simp_rw [orientationGramFactor_sum_right, sum_finsets_product_ite]
  have hlocal (z : ℂ) : (1 + conj z) + (z + 1) = (2 : ℂ) * ((1 + z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      ring
    · simp
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end EllipticLaw
