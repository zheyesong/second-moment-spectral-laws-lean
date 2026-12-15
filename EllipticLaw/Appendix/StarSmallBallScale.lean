module

public import EllipticLaw.Appendix.SmallBallScaleTransfer
public import EllipticLaw.Appendix.StarLogTransport

/-! # Appendix A.3: the actual star's full-scale estimate from its shift-uniform estimate -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

universe u

set_option backward.isDefEq.respectTransparency false

def starPaperB (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) : ℝ := Real.sqrt (starPaperBSq P D c)

theorem starPaperB_sq (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) : starPaperB P D c ^ 2 = starPaperBSq P D c :=
  Real.sq_sqrt (starPaperBSq_nonneg P D c)

theorem star_nonshift_smallBall_of_shiftSmallBall (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (_hc : c ≠ 0) (A : ℝ), 0 ≤ A →
      (0 < starPaperB P D c → ∀ w : ℂ,
        HasPowerSmallBall (starMeasure P D ι)
          (fun ω => (starPolynomialEval P D c ω - w) / (starPaperB P D c : ℂ)) A (1 / 24)) →
      HasPowerSmallBall (starMeasure P D ι)
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ))
        (A + 4 * V + 4) (1 / 48) := by
  obtain ⟨V, hV, hv⟩ := starPolynomial_paper_variance_bounds.{u} P D
  refine ⟨V, hV, ?_⟩
  intro ι _ _ c hc A hA hSB
  have hi : Integrable (fun ω => ‖starPolynomialEval P D c ω - c .constant‖ ^ 2) (starMeasure P D ι) :=
    memLp_norm_square_integrable ((starPolynomial_memLp P D c).sub (memLp_const _))
  have hscale : starPaperM P D c ^ 2 = ‖c .constant‖ ^ 2 + starPaperB P D c ^ 2 := by
    rw [starPaperM_sq, starPaperMSq_eq_constant_add_BSq, starPaperB_sq]
  have hvar : (∫ ω, ‖starPolynomialEval P D c ω - c .constant‖ ^ 2 ∂starMeasure P D ι) ≤
      V * starPaperB P D c ^ 2 := by
    rw [starPaperB_sq]
    exact (hv ι c).2
  have hh := smallBall_nonconstant_to_full_scale (starMeasure P D ι) (starPolynomialEval P D c)
    (c .constant) (Real.sqrt_nonneg _) (starPaperM_pos P D c hc) hA hV.le
    (by norm_num : (0 : ℝ) < 1 / 24) (by norm_num : (1 / 24 : ℝ) ≤ 2) hscale hi hvar hSB
  norm_num only [show (1 / 24 : ℝ) / 2 = 1 / 48 by norm_num] at hh
  exact hh

end EllipticLaw
