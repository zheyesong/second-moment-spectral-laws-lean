module

public import EllipticLaw.Appendix.RealStarCoefficients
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

abbrev realStarCrossIndex := OrderedEdge ι × (Fin P.dim × Fin P.dim)

def realStarCrossFactor (a : realStarCrossIndex (P := P) (ι := ι)) :=
  starFeatureFactor P D (.cross a.1 a.2.1 a.2.2)

theorem realStarCrossFactor_prod (a : realStarCrossIndex (P := P) (ι := ι))
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    (∏ b, realStarCrossFactor (D := D) a b (x b)) =
      (x (some a.1.1.1) a.2.1:ℂ)*(x (some a.1.1.2) a.2.2:ℂ) := by
  rw [realStarCrossFactor,starFeatureFactor_prod]
  rfl

theorem RealStarCoefficients.crossEval_tensor (c : RealStarCoefficients P D ι)
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    (∑ a : realStarCrossIndex (P := P) (ι := ι),
      (c.cross a.1 a.2.1 a.2.2:ℂ)*∏ b, realStarCrossFactor (D := D) a b (x b)) = (c.crossEval x:ℂ) := by
  simp only [realStarCrossFactor_prod,Fintype.sum_prod_type,RealStarCoefficients.crossEval,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc]

theorem RealStarCoefficients.crossEval_memLp (c : RealStarCoefficients P D ι) (L : StarSupportLaw P D) :
    MemLp (fun x => (c.crossEval x:ℂ)) 2 (Measure.pi L.blockMeasure) := by
  have he := funext c.crossEval_tensor
  rw [← he]
  apply memLp_finsetSum
  intro a _
  exact (tensor_memLp_two L.blockMeasure (realStarCrossFactor (D := D) a)
    (L.featureFactor_memLp (.cross a.1 a.2.1 a.2.2))).const_mul _

theorem RealStarCoefficients.crossEval_secondMoment (c : RealStarCoefficients P D ι)
    (L : StarSupportLaw P D) :
    (∫ x, c.crossEval x^2 ∂(Measure.pi L.blockMeasure)) =
      ∑ e : OrderedEdge ι, ∫ x,
        ‖coordinateBilinearForm (fun i j => (c.cross e i j:ℂ)) (x (some e.1.1)) (x (some e.1.2))‖^2
          ∂(Measure.pi L.blockMeasure) := by
  classical
  let cf : realStarCrossIndex (P := P) (ι := ι) → ℂ := fun a => (c.cross a.1 a.2.1 a.2.2:ℂ)
  let tf := realStarCrossFactor (P := P) (D := D) (ι := ι)
  let g : realStarCrossIndex (P := P) (ι := ι) → OrderedEdge ι := Prod.fst
  let S : OrderedEdge ι → Finset (Option ι) := fun e => {some e.1.1,some e.1.2}
  have hh := groupedSupportFeatures_second_moment L.blockMeasure cf tf g S
    (fun a b => L.featureFactor_memLp (.cross a.1 a.2.1 a.2.2) b)
    (fun a b hb => starFeatureFactor_outside P D (.cross a.1 a.2.1 a.2.2) b hb)
    (fun a b hb => L.featureFactor_centered (.cross a.1 a.2.1 a.2.2) b hb)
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
