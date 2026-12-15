module

public import EllipticLaw.Appendix.HeterogeneousStarLaw
public import EllipticLaw.Appendix.RealStarCrossOrthogonality
public import EllipticLaw.Appendix.StarComponentSupports
public import EllipticLaw.Appendix.IndependentCoordinateMaps
public import EllipticLaw.Appendix.TensorLp

/-! # Orthogonality of distinct cross-block pairs under every centered support law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem RealStarCoefficients.heterogeneous_crossEval_memLp (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι) :
    MemLp (fun x => (c.crossEval x:ℂ)) 2 (Measure.pi (heterogeneousBlockMeasure F)) := by
  have he := funext c.crossEval_tensor
  rw [← he]
  apply memLp_finsetSum
  intro a _
  exact (tensor_memLp_two (heterogeneousBlockMeasure F) (realStarCrossFactor (D := D) a)
    (fun b => (F b).featureFactor_memLp (.cross a.1 a.2.1 a.2.2) b)).const_mul _

theorem RealStarCoefficients.heterogeneous_crossEval_secondMoment (c : RealStarCoefficients P D ι)
    (F : HeterogeneousStarLaw P D ι) :
    (∫ x, c.crossEval x^2 ∂(Measure.pi (heterogeneousBlockMeasure F))) =
      ∑ e : OrderedEdge ι, ∫ x,
        ‖coordinateBilinearForm (fun i j => (c.cross e i j:ℂ)) (x (some e.1.1)) (x (some e.1.2))‖^2
          ∂(Measure.pi (heterogeneousBlockMeasure F)) := by
  classical
  let cf : realStarCrossIndex (P := P) (ι := ι) → ℂ := fun a => (c.cross a.1 a.2.1 a.2.2:ℂ)
  let tf := realStarCrossFactor (P := P) (D := D) (ι := ι)
  let g : realStarCrossIndex (P := P) (ι := ι) → OrderedEdge ι := Prod.fst
  let S : OrderedEdge ι → Finset (Option ι) := fun e => {some e.1.1,some e.1.2}
  have hh := groupedSupportFeatures_second_moment (heterogeneousBlockMeasure F) cf tf g S
    (fun a b => (F b).featureFactor_memLp (.cross a.1 a.2.1 a.2.2) b)
    (fun a b hb => starFeatureFactor_outside P D (.cross a.1 a.2.1 a.2.2) b hb)
    (fun a b hb => (F b).featureFactor_centered (.cross a.1 a.2.1 a.2.2) b hb)
    orderedEdge_option_support_injective
  have hg : ∀ (e : OrderedEdge ι) (x : (b : Option ι) → starBlockCoordinates P D b),
      groupedFeatureSum cf (fun a x => ∏ b, tf a b (x b)) g e x =
        coordinateBilinearForm (fun i j => (c.cross e i j:ℂ)) (x (some e.1.1)) (x (some e.1.2)) := by
    intro e x
    simp only [groupedFeatureSum,cf,tf,g,realStarCrossFactor_prod,Fintype.sum_prod_type,
      Prod.fst,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp [coordinateBilinearForm,mul_assoc]
  simp_rw [hg] at hh
  have he : ∀ x, (∑ a, cf a*∏ b, tf a b (x b)) = (c.crossEval x:ℂ) := c.crossEval_tensor
  simp_rw [he] at hh
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh

end EllipticLaw
