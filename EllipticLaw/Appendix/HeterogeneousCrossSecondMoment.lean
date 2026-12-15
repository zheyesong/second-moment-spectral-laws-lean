module

public import EllipticLaw.Appendix.HeterogeneousCrossOrthogonality
public import EllipticLaw.Appendix.BilinearSecondMomentUpper

/-! # Uniform cross-part variance for the actual original and approximation star laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem RealStarCoefficients.heterogeneous_crossEval_secondMoment_upper (c : RealStarCoefficients P D ι)
    (F : HeterogeneousStarLaw P D ι) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ j : ι, (∫ x : Coordinates P.dim, ‖x‖^2 ∂(F (some j)).pairMeasure) ≤ M) :
    Integrable (fun x => c.crossEval x^2) (Measure.pi (heterogeneousBlockMeasure F)) ∧
      (∫ x, c.crossEval x^2 ∂(Measure.pi (heterogeneousBlockMeasure F))) ≤ M^2*c.crossEnergy := by
  have hi := memLp_norm_square_integrable (c.heterogeneous_crossEval_memLp F)
  have hci : Integrable (fun x => c.crossEval x^2) (Measure.pi (heterogeneousBlockMeasure F)) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  refine ⟨hci,?_⟩
  rw [c.heterogeneous_crossEval_secondMoment F]
  have hEdge : ∀ e : OrderedEdge ι,
      (∫ x, ‖coordinateBilinearForm (fun i j => (c.cross e i j:ℂ))
        (x (some e.1.1)) (x (some e.1.2))‖^2 ∂(Measure.pi (heterogeneousBlockMeasure F))) ≤
        M^2*(∑ i, ∑ j, (c.cross e i j)^2) := by
    intro e
    let K : Fin P.dim → Fin P.dim → ℂ := fun i j => (c.cross e i j:ℂ)
    obtain ⟨hki,hkb⟩ := coordinateBilinearForm_secondMoment_upper
      (F (some e.1.1)).pairMeasure (F (some e.1.2)).pairMeasure
      (F (some e.1.1)).pairCoordinates_memLp (F (some e.1.2)).pairCoordinates_memLp K
    have hp := measurePreserving_two_evaluations (heterogeneousBlockMeasure F) (some e.1.1) (some e.1.2)
      (by intro h; exact (ne_of_lt e.2) (Option.some.inj h))
    have he := integral_comp_measurePreserving hp hki.aestronglyMeasurable
    rw [he]
    change (∫ p : Coordinates P.dim × Coordinates P.dim,
      ‖coordinateBilinearForm K p.1 p.2‖^2
        ∂(F (some e.1.1)).pairMeasure.prod (F (some e.1.2)).pairMeasure) ≤ _
    have hproduct :
        (∫ x : Coordinates P.dim, ‖x‖^2 ∂(F (some e.1.1)).pairMeasure)*
        (∫ x : Coordinates P.dim, ‖x‖^2 ∂(F (some e.1.2)).pairMeasure) ≤ M^2 := by
      have h := mul_le_mul (hm e.1.1) (hm e.1.2)
        (integral_nonneg (fun _ => sq_nonneg _)) hM
      simpa only [pow_two] using! h
    have hEc : 0 ≤ coefficientEnergy (fun ij : Fin P.dim × Fin P.dim => K ij.1 ij.2) := coefficientEnergy_nonneg _
    have hMul := mul_le_mul_of_nonneg_left hproduct hEc
    have hcoef : coefficientEnergy (fun ij : Fin P.dim × Fin P.dim => K ij.1 ij.2) =
        ∑ i, ∑ j, (c.cross e i j)^2 := by
      simp only [coefficientEnergy,K,Fintype.sum_prod_type,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [hcoef] at hkb hMul
    nlinarith
  calc
    _ ≤ ∑ e : OrderedEdge ι, M^2*(∑ i, ∑ j, (c.cross e i j)^2) := Finset.sum_le_sum (fun e _ => hEdge e)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem heterogeneous_realStar_cross_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι),
      Integrable (fun x => c.crossEval x^2) (Measure.pi (heterogeneousBlockMeasure F)) ∧
      (∫ x, c.crossEval x^2 ∂(Measure.pi (heterogeneousBlockMeasure F))) ≤ V*c.crossEnergy := by
  have hP := P.coordinateControl_nonneg
  refine ⟨(2*P.coordinateControl+1)^2,sq_pos_of_pos (by positivity),?_⟩
  intro ι _ _ c F
  apply c.heterogeneous_crossEval_secondMoment_upper F (by positivity : 0 ≤ 2*P.coordinateControl+1)
  intro j
  exact (F (some j)).pair_norm_square_bound.trans (by linarith)

end EllipticLaw
