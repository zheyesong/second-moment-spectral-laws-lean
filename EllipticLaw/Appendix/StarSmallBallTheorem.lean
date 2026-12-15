module

public import EllipticLaw.Appendix.ComplexStarSmallBall
public import EllipticLaw.Appendix.ComplexStarSecondMoment

/-! # Appendix A.3: the full uniform star small-ball estimates are proved

The constant depends on the fixed pair and diagonal laws. It is independent of
star size, coefficients, shift, and the bounded-approximation stage.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem star_full_smallBall_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ), c ≠ 0 → ∀ m : Option ℕ,
      HasPowerSmallBall (starLawFamily P D m ι)
        (fun ω => starPolynomialEval P D c ω/(starPaperM P D c:ℂ)) A (1/48) := by
  obtain ⟨C,hC,hShift⟩ := star_shift_smallBall_uniform P D
  obtain ⟨V,hV,hVar⟩ := star_variance_upper_uniform P D
  refine ⟨C+4*V+4,by linarith,?_⟩
  intro ι _ _ c hc m
  have hscale : starPaperM P D c^2 = ‖c .constant‖^2+starPaperB P D c^2 := by
    rw [starPaperM_sq,starPaperMSq_eq_constant_add_BSq,starPaperB_sq]
  obtain ⟨hi,hv⟩ := hVar c m
  have hv' : (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(starLawFamily P D m ι)) ≤
      V*starPaperB P D c^2 := by rwa [starPaperB_sq]
  have hh := smallBall_nonconstant_to_full_scale (starLawFamily P D m ι) (starPolynomialEval P D c)
    (c .constant) (Real.sqrt_nonneg _) (starPaperM_pos P D c hc) (by linarith : 0 ≤ C) hV.le
    (by norm_num : (0:ℝ) < 1/24) (by norm_num : (1/24:ℝ) ≤ 2) hscale hi hv'
    (fun hB w => hShift c m hB w)
  norm_num only [show ((1/24:ℝ)/2) = 1/48 by norm_num] at hh
  exact hh

theorem original_and_bounded_star_smallBall (P : PairLaw) (D : DiagonalLaw) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
        HasPowerSmallBall (starMeasure P D (Fin n))
          (fun ω => starPolynomialEval P D c ω/(starPaperM P D c:ℂ)) A (1/48)) ∧
      (∀ (m n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
        HasPowerSmallBall ((boundedStarSupportLaw P D m).starMeasure (Fin n))
          (fun ω => starPolynomialEval P D c ω/(starPaperM P D c:ℂ)) A (1/48)) := by
  obtain ⟨A,hA,hh⟩ := star_full_smallBall_uniform P D
  exact ⟨A,by linarith,fun n c hc => hh c hc none,fun m n c hc => hh c hc (some m)⟩

end EllipticLaw
