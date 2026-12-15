module

public import EllipticLaw.Section4.FockWordOperators

/-! # Every Fock basis vector is a circular star-polynomial vacuum vector -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {κ : Type*} [DecidableEq κ]

theorem fockLetter_mem_polynomial (a : κ × Bool) : fockLetter a ∈ fockCircularPolynomialAlgebra κ := by
  have h := StarAlgebra.subset_adjoin ℂ (Set.range (fockCircular (κ := κ))) (Set.mem_range_self a.1)
  rcases a with ⟨k,b⟩
  cases b
  · exact h
  · exact star_mem h

theorem fockLetter_eq_creation_add_annihilation (a : κ × Bool) :
    fockLetter a = fockCreation a + ContinuousLinearMap.adjoint (fockCreation (flipFockLetter a)) := by
  rcases a with ⟨k,b⟩
  cases b <;> simp [fockLetter, fockCircular, flipFockLetter, map_add,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

theorem fockLetter_basis (a : κ × Bool) (w : List (κ × Bool)) :
    fockLetter a (fockBasis w) = fockBasis (a :: w) +
      ContinuousLinearMap.adjoint (fockCreation (flipFockLetter a)) (fockBasis w) := by
  rw [fockLetter_eq_creation_add_annihilation, ContinuousLinearMap.add_apply, fockCreation_basis]

theorem exists_fockPolynomial_vacuum_basis (w : List (κ × Bool)) :
    ∃ P ∈ fockCircularPolynomialAlgebra κ, P fockVacuum = fockBasis w := by
  have hAll : ∀ n : ℕ, ∀ w : List (κ × Bool), w.length = n →
      ∃ P ∈ fockCircularPolynomialAlgebra κ, P fockVacuum = fockBasis w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn
      cases w with
      | nil => exact ⟨1, one_mem _, rfl⟩
      | cons a v =>
        have hvLen : v.length < n := by simp only [List.length_cons] at hn; omega
        obtain ⟨P, hP, hPv⟩ := ih v.length hvLen v rfl
        have hQ : ∃ Q ∈ fockCircularPolynomialAlgebra κ,
            Q fockVacuum = ContinuousLinearMap.adjoint (fockCreation (flipFockLetter a)) (fockBasis v) := by
          cases v with
          | nil =>
            refine ⟨0, zero_mem _, ?_⟩
            exact (fockAnnihilation_vacuum _).symm
          | cons b u =>
            have huLen : u.length < n := by simp only [List.length_cons] at hvLen; omega
            by_cases hab : flipFockLetter a = b
            · obtain ⟨Q, hQ, hQu⟩ := ih u.length huLen u rfl
              refine ⟨Q, hQ, ?_⟩
              rw [show fockBasis (b :: u) = lp.single 2 (b :: u) 1 from rfl,
                fockAnnihilation_single, if_pos hab]
              exact hQu
            · refine ⟨0, zero_mem _, ?_⟩
              rw [show fockBasis (b :: u) = lp.single 2 (b :: u) 1 from rfl,
                fockAnnihilation_single, if_neg hab]
              rfl
        obtain ⟨Q, hQ, hQv⟩ := hQ
        refine ⟨fockLetter a * P - Q, sub_mem (mul_mem (fockLetter_mem_polynomial a) hP) hQ, ?_⟩
        change fockLetter a (P fockVacuum) - Q fockVacuum = _
        rw [hPv, hQv, fockLetter_basis]
        abel
  exact hAll w.length w rfl

theorem fockPolynomialVacuum_inner_ext {ξ ψ : CircularFockSpace κ}
    (h : ∀ P ∈ fockCircularPolynomialAlgebra κ,
      inner ℂ (P fockVacuum) ξ = inner ℂ (P fockVacuum) ψ) : ξ = ψ := by
  apply lp.ext
  funext w
  obtain ⟨P, hP, hPw⟩ := exists_fockPolynomial_vacuum_basis w
  have he := h P hP
  rw [hPw, inner_fockBasis, inner_fockBasis] at he
  exact he

end EllipticLaw.Section4
