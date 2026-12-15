module

public import EllipticLaw.Section5.CompactCFCMomentConvergence

/-! # Continuous-functional-calculus expectations depend only on moments

This compares operators in two unrelated C-star algebras. The functionals need
only be bounded and complex linear; no representation map is assumed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem cfc_expectation_polynomial (φ : A →L[ℂ] ℂ) (X : A) (hX : IsSelfAdjoint X)
    (p : Polynomial ℝ) : φ (cfc p.eval X) =
      ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℂ) * φ (X ^ k) := by
  rw [cfc_polynomial p X hX, Polynomial.aeval_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hReal := φ.map_smul_of_tower (p.coeff k) (X ^ k)
  simpa only [Complex.real_smul, smul_eq_mul] using hReal

theorem cfc_expectation_approximation (φ : A →L[ℂ] ℂ) (X : A) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ X)) (hg : ContinuousOn g (spectrum ℝ X))
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x ∈ spectrum ℝ X, |f x - g x| ≤ δ) :
    ‖φ (cfc f X) - φ (cfc g X)‖ ≤ ‖φ‖ * δ := by
  have hCFC : ‖cfc (fun x => f x - g x) X‖ ≤ δ := by
    apply norm_cfc_le hδ
    simpa only [Real.norm_eq_abs] using hfg
  rw [← map_sub, ← cfc_sub f g X hf hg]
  exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hCFC (norm_nonneg φ))

theorem cfc_expectation_eq_of_moments (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (X : A) (Y : B) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {a b : ℝ} (hSX : spectrum ℝ X ⊆ Set.Icc a b) (hSY : spectrum ℝ Y ⊆ Set.Icc a b)
    (hMom : ∀ k : ℕ, φ (X ^ k) = ψ (Y ^ k))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    φ (cfc f X) = ψ (cfc f Y) := by
  have hPoly (p : Polynomial ℝ) : φ (cfc p.eval X) = ψ (cfc p.eval Y) := by
    simp only [cfc_expectation_polynomial φ X hX, cfc_expectation_polynomial ψ Y hY, hMom]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let C := ‖φ‖ + ‖ψ‖
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf δ hδ
  have hEX : ‖φ (cfc f X) - φ (cfc p.eval X)‖ ≤ ‖φ‖ * δ := by
    apply cfc_expectation_approximation φ X f p.eval (hf.mono hSX) p.continuous.continuousOn hδ.le
    intro x hx
    simpa only [abs_sub_comm] using (hp x (hSX hx)).le
  have hEY : ‖ψ (cfc f Y) - ψ (cfc p.eval Y)‖ ≤ ‖ψ‖ * δ := by
    apply cfc_expectation_approximation ψ Y f p.eval (hf.mono hSY) p.continuous.continuousOn hδ.le
    intro x hx
    simpa only [abs_sub_comm] using (hp x (hSY hx)).le
  have hTri := dist_triangle (φ (cfc f X)) (φ (cfc p.eval X)) (ψ (cfc f Y))
  rw [hPoly p] at hTri
  rw [hPoly p] at hEX
  simp only [dist_eq_norm, norm_sub_rev (ψ (cfc p.eval Y)) (ψ (cfc f Y))] at hTri
  have hδC : δ * (C + 1) = ε := div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)
  have hBound : ‖φ (cfc f X) - ψ (cfc f Y)‖ ≤ C * δ := by
    dsimp [C]
    linarith
  nlinarith

end EllipticLaw.Abstract
