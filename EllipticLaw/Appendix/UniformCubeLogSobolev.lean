module

public import EllipticLaw.Appendix.RadiusCubeLogSobolev
public import EllipticLaw.Appendix.FrechetCoordinateDerivatives

/-! # Appendix A.5: the cube inequality on the actual Euclidean uniform law -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniformCube_coordinate_logSobolev (n : ℕ) {R : ℝ} (hR : 0 < R)
    (f : (Fin n → ℝ) → ℝ) (g : Fin n → (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hD : HasCoordinateDerivatives f g) :
    functionalEntropy (uniformCube n R) (fun x => f (WithLp.ofLp x) ^ 2) ≤
      (16 * R ^ 2) * ∫ x, coordinateDerivativeEnergy g (WithLp.ofLp x) ∂uniformCube n R := by
  let : Fact (0 < R) := ⟨hR⟩
  have hMP := radiusCubeCoordinates_measurePreserving R n
  have h1 := functionalEntropy_comp_measurePreserving hMP
    ((hf.measurable.comp (PiLp.volume_preserving_ofLp (Fin n)).measurable).pow_const 2)
  have h2 := integral_comp_measurePreserving hMP
    ((coordinateDerivativeEnergy_continuous hg).measurable.comp
      (PiLp.volume_preserving_ofLp (Fin n)).measurable).aestronglyMeasurable
  change functionalEntropy (radiusCubeProbability R n) (fun x => f (radiusCubeReal x) ^ 2) =
    functionalEntropy (uniformCube n R) (fun x => f (WithLp.ofLp x) ^ 2) at h1
  change (∫ x, coordinateDerivativeEnergy g (radiusCubeReal x) ∂radiusCubeProbability R n) =
    ∫ x, coordinateDerivativeEnergy g (WithLp.ofLp x) ∂uniformCube n R at h2
  rw [← h1, ← h2]
  exact radiusCube_logSobolev R n f g hf hg hD

theorem uniformCube_C1_coordinate_logSobolev (n : ℕ) {R : ℝ} (hR : 0 < R)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) :
    functionalEntropy (uniformCube n R) (fun x => f (WithLp.ofLp x) ^ 2) ≤
      (16 * R ^ 2) * ∫ x, coordinateDerivativeEnergy (frechetCoordinateDerivatives f) (WithLp.ofLp x)
        ∂uniformCube n R :=
  uniformCube_coordinate_logSobolev n hR f (frechetCoordinateDerivatives f) hf.continuous
    (frechetCoordinateDerivatives_continuous hf) (contDiff_hasCoordinateDerivatives hf)

end EllipticLaw
