module
public import EllipticLaw.Section4.FockSpatialVonNeumannTrace
public import EllipticLaw.Section4.FockBrownPointwisePotential

/-! # The literal Brown trace-log in the concrete finite von Neumann amplification -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

instance fockSpatialProfile_order : PartialOrder (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  CStarAlgebra.spectralOrder _
instance fockSpatialProfile_starOrderedRing : StarOrderedRing (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  CStarAlgebra.spectralOrderedRing _

def fockSpatialProfileEmbedding : FockProfileMatrixAlgebra ι →⋆ₐ[ℂ]
    (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  fockSpatialMatrixEmbedding.comp fockProfileVonNeumannEmbedding

def fockSpatialDeformedMatrix (S : Profile ι) (a : ι → ℂ) :
    (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  fockSpatialProfileEmbedding (fockDeformedMatrix S a)

def fockSpatialRegularizedSquaredModulus (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) :
    (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  let Y := fockSpatialDeformedMatrix S a - algebraMap ℂ (fockSpatialProfileVonNeumann ι).toStarSubalgebra z
  Y * star Y + (η ^ 2) • 1

def fockSpatialRegularizedLogPotential (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) : ℝ :=
  (fockSpatialMatrixTrace (cfc Real.log (fockSpatialRegularizedSquaredModulus S a η z))).re / 2

theorem fockSpatialProfileEmbedding_continuous : Continuous (fockSpatialProfileEmbedding (ι := ι)) := by
  exact (vonNeumannAmplificationMatrixMap_continuous (fockCircularVonNeumannAlgebra (ι × ι))).comp
    fockProfileVonNeumannEmbedding_continuous

theorem fockSpatialProfileEmbedding_trace (X : FockProfileMatrixAlgebra ι) :
    fockSpatialMatrixTrace (fockSpatialProfileEmbedding X) = fockNormalizedMatrixTrace X := by
  change fockSpatialMatrixTrace (fockSpatialMatrixEmbedding (fockProfileVonNeumannEmbedding X)) = _
  rw [fockSpatialMatrixTrace_embedding, fockVonNeumannNormalizedMatrixTrace_restrict]

theorem fockSpatialProfileEmbedding_squaredModulus (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) :
    fockSpatialProfileEmbedding (fockRegularizedSquaredModulus S a η z) =
      fockSpatialRegularizedSquaredModulus S a η z := by
  have hZ : fockSpatialProfileEmbedding ((algebraMap ℂ (FockProfileMatrixAlgebra ι)) z) =
      algebraMap ℂ (fockSpatialProfileVonNeumann ι).toStarSubalgebra z :=
    (fockSpatialProfileEmbedding (ι := ι)).commutes z
  have hsc : fockSpatialProfileEmbedding ((η ^ 2) • (1 : FockProfileMatrixAlgebra ι)) =
      (η ^ 2) • (1 : (fockSpatialProfileVonNeumann ι).toStarSubalgebra) := by
    exact ((fockSpatialProfileEmbedding (ι := ι)).toAlgHom.map_smul_of_tower (η ^ 2)
      (1 : FockProfileMatrixAlgebra ι)).trans
        (congrArg (fun q : (fockSpatialProfileVonNeumann ι).toStarSubalgebra => (η ^ 2) • q)
          (map_one (fockSpatialProfileEmbedding (ι := ι))))
  unfold fockRegularizedSquaredModulus fockSpatialRegularizedSquaredModulus fockSpatialDeformedMatrix
  rw [map_add (fockSpatialProfileEmbedding (ι := ι)), map_mul (fockSpatialProfileEmbedding (ι := ι)),
    map_star (fockSpatialProfileEmbedding (ι := ι)), map_sub (fockSpatialProfileEmbedding (ι := ι)), hZ, hsc]

theorem fockSpatialProfileEmbedding_cfc (f : ℝ → ℝ) (X : FockProfileMatrixAlgebra ι)
    (hf : ContinuousOn f (spectrum ℝ X)) (hX : IsSelfAdjoint X) :
    fockSpatialProfileEmbedding (cfc f X) = cfc f (fockSpatialProfileEmbedding X) :=
  (fockSpatialProfileEmbedding (ι := ι)).map_cfc f X hf fockSpatialProfileEmbedding_continuous hX
    (hX.map (fockSpatialProfileEmbedding (ι := ι)))

theorem fockSpatialRegularizedLogPotential_eq (S : Profile ι) (a : ι → ℂ) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    fockSpatialRegularizedLogPotential S a η z = fockRegularizedLogPotential S a η z := by
  unfold fockSpatialRegularizedLogPotential fockRegularizedLogPotential
  rw [← fockSpatialProfileEmbedding_squaredModulus,
    ← fockSpatialProfileEmbedding_cfc Real.log _ (fockRegularizedSquaredModulus_log_continuousOn S a hη z)
      (fockRegularizedSquaredModulus_selfAdjoint S a η z), fockSpatialProfileEmbedding_trace]

theorem fockBrownMeasure_spatial_cfc_limit_off_centers (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => fockSpatialRegularizedLogPotential S a (η n) z) atTop
      (nhds (measureLogPotential (fockBrownMeasure S hS a) z)) := by
  simp_rw [fockSpatialRegularizedLogPotential_eq S a (hη _) z]
  exact fockBrownMeasure_cfc_limit_off_centers S hS a z hz η hη hlim

end EllipticLaw.Section4
