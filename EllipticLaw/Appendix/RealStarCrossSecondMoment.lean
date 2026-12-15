module

public import EllipticLaw.Appendix.RealStarCrossOrthogonality
public import EllipticLaw.Appendix.BilinearSecondMomentUpper

/-! # Uniform cross-part variance for the actual original and approximation star laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem RealStarCoefficients.crossEval_secondMoment_upper (c : RealStarCoefficients P D ι)
    (L : StarSupportLaw P D) {M : ℝ} (hM : 0 ≤ M)
    (hm : (∫ x : Coordinates P.dim, ‖x‖^2 ∂L.pairMeasure) ≤ M) :
    Integrable (fun x => c.crossEval x^2) (Measure.pi L.blockMeasure) ∧
      (∫ x, c.crossEval x^2 ∂(Measure.pi L.blockMeasure)) ≤ M^2*c.crossEnergy := by
  have hi := memLp_norm_square_integrable (c.crossEval_memLp L)
  have hci : Integrable (fun x => c.crossEval x^2) (Measure.pi L.blockMeasure) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  refine ⟨hci,?_⟩
  rw [c.crossEval_secondMoment L]
  have hEdge : ∀ e : OrderedEdge ι,
      (∫ x, ‖coordinateBilinearForm (fun i j => (c.cross e i j:ℂ))
        (x (some e.1.1)) (x (some e.1.2))‖^2 ∂(Measure.pi L.blockMeasure)) ≤
        M^2*(∑ i, ∑ j, (c.cross e i j)^2) := by
    intro e
    let K : Fin P.dim → Fin P.dim → ℂ := fun i j => (c.cross e i j:ℂ)
    obtain ⟨hki,hkb⟩ := coordinateBilinearForm_secondMoment_upper L.pairMeasure L.pairMeasure
      L.pairCoordinates_memLp L.pairCoordinates_memLp K
    have hp := measurePreserving_two_evaluations L.blockMeasure (some e.1.1) (some e.1.2)
      (by intro h; exact (ne_of_lt e.2) (Option.some.inj h))
    have he := integral_comp_measurePreserving hp hki.aestronglyMeasurable
    rw [he]
    have hm0 : 0 ≤ ∫ x : Coordinates P.dim, ‖x‖^2 ∂L.pairMeasure := integral_nonneg (fun _ => sq_nonneg _)
    have hsq := pow_le_pow_left₀ hm0 hm 2
    have hEc : 0 ≤ coefficientEnergy (fun ij : Fin P.dim × Fin P.dim => K ij.1 ij.2) := coefficientEnergy_nonneg _
    have hMul := mul_le_mul_of_nonneg_left hsq hEc
    have hcoef : coefficientEnergy (fun ij : Fin P.dim × Fin P.dim => K ij.1 ij.2) =
        ∑ i, ∑ j, (c.cross e i j)^2 := by
      simp only [coefficientEnergy,K,Fintype.sum_prod_type,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [hcoef] at hkb hMul
    nlinarith
  calc
    _ ≤ ∑ e : OrderedEdge ι, M^2*(∑ i, ∑ j, (c.cross e i j)^2) := Finset.sum_le_sum (fun e _ => hEdge e)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem realStar_cross_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (m : Option ℕ),
      Integrable (fun x => c.crossEval x^2) (Measure.pi (realStarBlockLawFamily P D m)) ∧
      (∫ x, c.crossEval x^2 ∂(Measure.pi (realStarBlockLawFamily P D m))) ≤ V*c.crossEnergy := by
  obtain ⟨D0,M,hM,hDensity,hMoment⟩ := P.coordinateLawFamily_uniform_bounds
  refine ⟨(M+1)^2,sq_pos_of_pos (by linarith),?_⟩
  intro ι _ _ c m
  cases m with
  | none =>
    have he : realStarBlockLawFamily P D (none : Option ℕ) (ι := ι) =
        (originalStarSupportLaw P D).blockMeasure := by funext b; cases b <;> rfl
    rw [he]
    apply c.crossEval_secondMoment_upper _ (by linarith : 0 ≤ M+1)
    change (∫ x : Coordinates P.dim, ‖x‖^2 ∂(P.coordinateLawFamily none)) ≤ M+1
    exact (hMoment none).trans (by linarith)
  | some n =>
    have he : realStarBlockLawFamily P D (some n) (ι := ι) =
        (boundedStarSupportLaw P D n).blockMeasure := by funext b; cases b <;> rfl
    rw [he]
    apply c.crossEval_secondMoment_upper _ (by linarith : 0 ≤ M+1)
    change (∫ x : Coordinates P.dim, ‖x‖^2 ∂(P.coordinateLawFamily (some n))) ≤ M+1
    exact (hMoment (some n)).trans (by linarith)

end EllipticLaw
