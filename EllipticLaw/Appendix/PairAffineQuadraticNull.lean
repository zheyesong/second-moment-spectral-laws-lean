module

public import EllipticLaw.Appendix.LineSectionNull
public import EllipticLaw.Appendix.CovariancePositivity

/-! # Appendix A.3--A.4: nonzero affine-quadratic one-pair polynomials have null zero sets -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.exists_nonzero_product (P : PairLaw) : ∃ v : Coordinates P.dim, P.U v * P.V v ≠ 0 := by
  have h : ∀ᵐ v ∂P.law, P.U v * P.V v ≠ 0 := by
    simpa only [ae_iff, not_not] using P.product_levelSet_null 0
  exact h.exists

theorem PairLaw.affineQuadratic_zeroSet_volume_null (P : PairLaw)
    (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β c : ℂ) (hnonzero : β ≠ 0 ∨ L ≠ 0 ∨ c ≠ 0) :
    volume {x : Coordinates P.dim | β * (P.U x * P.V x) + L x + c = 0} = 0 := by
  have hm : Measurable (fun x : Coordinates P.dim => β * (P.U x * P.V x) + L x + c) :=
    (((continuous_const.mul P.product_continuous).add L.continuous_of_finiteDimensional).add continuous_const).measurable
  by_cases hβ : β = 0
  · by_cases hL : L = 0
    · have hc : c ≠ 0 := by tauto
      simp [hβ, hL, hc]
    · obtain ⟨v, hv⟩ : ∃ v : Coordinates P.dim, L v ≠ 0 := by
        by_contra! h
        apply hL
        ext x
        exact h x
      apply zeroSet_null_of_polynomial_lines volume
        (fun x : Coordinates P.dim => β * (P.U x * P.V x) + L x + c) hm v
      intro x
      let p : Polynomial ℂ := C (L v) * X + C (L x + c)
      refine ⟨p, ?_, ?_⟩
      · intro hp
        have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) hp
        have he : p.coeff 1 = L v := by simp [p]
        rw [he, coeff_zero] at hc
        exact hv hc
      · intro t
        simp only [hβ, zero_mul, zero_add, map_add, map_smul, Complex.real_smul,
          p, eval_add, eval_mul, eval_C, eval_X]
        ring
  · obtain ⟨v, hv⟩ := P.exists_nonzero_product
    apply zeroSet_null_of_polynomial_lines volume
      (fun x : Coordinates P.dim => β * (P.U x * P.V x) + L x + c) hm v
    intro x
    let A := β * (P.U v * P.V v)
    let B := β * (P.U x * P.V v + P.U v * P.V x) + L v
    let C0 := β * (P.U x * P.V x) + L x + c
    let p : Polynomial ℂ := C A * X ^ 2 + C B * X + C C0
    have hA : A ≠ 0 := mul_ne_zero hβ hv
    refine ⟨p, ?_, ?_⟩
    · intro hp
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff 2) hp
      have he : p.coeff 2 = A := by simp [p]
      rw [he, coeff_zero] at hc
      exact hA hc
    · intro t
      simp only [map_add, map_smul, Complex.real_smul, p, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp [A, B, C0]
      ring

theorem PairLaw.affineQuadratic_zeroSet_null (P : PairLaw)
    (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β c : ℂ) (hnonzero : β ≠ 0 ∨ L ≠ 0 ∨ c ≠ 0) :
    P.law {x : Coordinates P.dim | β * (P.U x * P.V x) + L x + c = 0} = 0 := by
  obtain ⟨C0, hC⟩ := P.bounded_density
  have h := hC {x : Coordinates P.dim | β * (P.U x * P.V x) + L x + c = 0}
  have hz : P.law {x : Coordinates P.dim | β * (P.U x * P.V x) + L x + c = 0} ≤ 0 := by
    simpa only [Measure.smul_apply, smul_eq_mul, P.affineQuadratic_zeroSet_volume_null L β c hnonzero, mul_zero] using h
  exact nonpos_iff_eq_zero.mp hz

end EllipticLaw
