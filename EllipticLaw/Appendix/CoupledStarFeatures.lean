module

public import EllipticLaw.Appendix.CoupledStarMeasure

/-! # Appendix A.4: doubled centered features on independent coupled blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def signedStarCoefficient (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (a : StarFeatureIndex ι P.dim D.dim × Bool) : ℂ := if a.2 then c a.1 else -(c a.1)

def coupledStarFeatureFactor (a : StarFeatureIndex ι P.dim D.dim × Bool) :
    (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b → ℂ :=
  fun b ω => starFeatureFactor P D a.1 b (if a.2 then ω.1 else ω.2)

theorem coupledStarFeatureFactor_memLp (C : StarSupportCoupling P D)
    (a : StarFeatureIndex ι P.dim D.dim × Bool) (b : Option ι) :
    MemLp (coupledStarFeatureFactor a b) 2 (C.blockMeasure b) := by
  rcases a with ⟨f, s⟩
  cases s with
  | false =>
    simpa only [coupledStarFeatureFactor, Bool.false_eq_true, ite_false, Function.comp_def] using!
      (C.target.featureFactor_memLp f b).comp_measurePreserving (C.block_snd_preserving b)
  | true =>
    simpa only [coupledStarFeatureFactor, ite_true, Function.comp_def] using!
      (starFeatureFactor_memLp P D f b).comp_measurePreserving (C.block_fst_preserving b)

theorem coupledStarFeatureFactor_outside (a : StarFeatureIndex ι P.dim D.dim × Bool) (b : Option ι)
    (hb : b ∉ starComponentSupport (starFeatureComponent a.1)) :
    coupledStarFeatureFactor a b = 1 := by
  funext ω
  unfold coupledStarFeatureFactor
  have h := starFeatureFactor_outside P D a.1 b (by rwa [starFeatureSupport_eq_component])
  rw [h]
  rfl

theorem coupledStarFeatureFactor_centered (C : StarSupportCoupling P D)
    (a : StarFeatureIndex ι P.dim D.dim × Bool) (b : Option ι)
    (hb : b ∈ starComponentSupport (starFeatureComponent a.1)) :
    (∫ ω, coupledStarFeatureFactor a b ω ∂C.blockMeasure b) = 0 := by
  have hs : b ∈ starFeatureSupport P D a.1 := by rwa [starFeatureSupport_eq_component]
  rcases a with ⟨f, s⟩
  cases s with
  | false =>
    change (∫ ω, starFeatureFactor P D f b ω.2 ∂C.blockMeasure b) = 0
    rw [integral_comp_measurePreserving (C.block_snd_preserving b)
      ((C.target.featureFactor_memLp f b).integrable (by norm_num)).aestronglyMeasurable]
    exact C.target.featureFactor_centered f b hs
  | true =>
    change (∫ ω, starFeatureFactor P D f b ω.1 ∂C.blockMeasure b) = 0
    rw [integral_comp_measurePreserving (C.block_fst_preserving b)
      ((starFeatureFactor_memLp P D f b).integrable (by norm_num)).aestronglyMeasurable]
    exact starFeatureFactor_centered P D f b hs

theorem coupledStarFeatureFactor_prod (a : StarFeatureIndex ι P.dim D.dim × Bool)
    (x : (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) :
    (∏ b, coupledStarFeatureFactor a b (x b)) =
      if a.2 then starFeatureValue P D a.1 (coupledStarLeft x)
        else starFeatureValue P D a.1 (coupledStarRight x) := by
  rcases a with ⟨f, s⟩
  cases s <;> simp only [coupledStarFeatureFactor, Bool.false_eq_true, ite_false, ite_true]
  · exact starFeatureFactor_prod P D f (fun b => (x b).2)
  · exact starFeatureFactor_prod P D f (fun b => (x b).1)

theorem signedStarFeatureSum (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (x : (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) :
    (∑ a : StarFeatureIndex ι P.dim D.dim × Bool,
      signedStarCoefficient c a * ∏ b, coupledStarFeatureFactor a b (x b)) =
      starPolynomialEval P D c (coupledStarLeft x) - starPolynomialEval P D c (coupledStarRight x) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signedStarCoefficient, coupledStarFeatureFactor_prod,
    Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  unfold starPolynomialEval
  abel

theorem signedStarComponentSum (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι)
    (x : (b : Option ι) → coupledStarBlockCoordinates (P := P) (D := D) b) :
    groupedFeatureSum (signedStarCoefficient c) (fun a x => ∏ b, coupledStarFeatureFactor a b (x b))
      (fun a => starFeatureComponent a.1) g x =
      starComponent P D c g (coupledStarLeft x) - starComponent P D c g (coupledStarRight x) := by
  unfold starComponent
  unfold groupedFeatureSum
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signedStarCoefficient, coupledStarFeatureFactor_prod,
    Bool.false_eq_true, ite_false, ite_true]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : starFeatureComponent a = g
  · simp [h]
    ring
  · simp [h]

end EllipticLaw
