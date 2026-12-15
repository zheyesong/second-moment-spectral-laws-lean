module

public import EllipticLaw.Appendix.StarComponentSupports

/-! # Appendix A.3: exact second moments by independent support component -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starComponent (c : StarFeatureIndex ι P.dim D.dim → ℂ) (g : StarComponentIndex ι)
    (ω : StarCoordinates P D ι) : ℂ :=
  groupedFeatureSum c (starFeatureValue P D) starFeatureComponent g ω

theorem starPolynomialEval_eq_components (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (ω : StarCoordinates P D ι) :
    starPolynomialEval P D c ω = ∑ g, starComponent P D c g ω :=
  (sum_groupedFeatureSum c (starFeatureValue P D) starFeatureComponent ω).symm

theorem starPolynomial_secondMoment_by_components (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) =
      ∑ g, ∫ ω, ‖starComponent P D c g ω‖ ^ 2 ∂starMeasure P D ι := by
  let e := starBlockSampleEquiv P D ι
  have hpres := starBlockSampleEquiv_measurePreserving P D ι
  calc
    _ = ∫ x, ‖starPolynomialEval P D c (e x)‖ ^ 2 ∂Measure.pi (starBlockMeasure P D) :=
      (hpres.integral_comp' (fun ω => ‖starPolynomialEval P D c ω‖ ^ 2)).symm
    _ = ∑ g, ∫ x, ‖groupedFeatureSum c
        (fun a x => ∏ b, starFeatureFactor P D a b (x b)) starFeatureComponent g x‖ ^ 2
          ∂Measure.pi (starBlockMeasure P D) := by
      have he (x : (b : Option ι) → starBlockCoordinates P D b) :
          starPolynomialEval P D c (e x) = ∑ a, c a * ∏ b, starFeatureFactor P D a b (x b) := by
        unfold starPolynomialEval
        apply Finset.sum_congr rfl
        intro a _
        rw [starFeatureFactor_prod]
      simp_rw [he]
      exact groupedSupportFeatures_second_moment (starBlockMeasure P D) c
        (starFeatureFactor P D) starFeatureComponent starComponentSupport
        (starFeatureFactor_memLp P D)
        (fun a b hb => starFeatureFactor_outside P D a b (by rwa [starFeatureSupport_eq_component]))
        (fun a b hb => starFeatureFactor_centered P D a b (by rwa [starFeatureSupport_eq_component]))
        starComponentSupport_injective
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      calc
        _ = ∫ x, ‖starComponent P D c g (e x)‖ ^ 2 ∂Measure.pi (starBlockMeasure P D) := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [starComponent, groupedFeatureSum, starFeatureFactor_prod, e]
        _ = _ := by
          simpa only [e] using! hpres.integral_comp' (fun ω => ‖starComponent P D c g ω‖ ^ 2)

end EllipticLaw
