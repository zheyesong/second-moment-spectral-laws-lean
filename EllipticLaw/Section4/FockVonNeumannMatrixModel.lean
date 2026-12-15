module

public import EllipticLaw.Section4.FockVonNeumannTrace
public import EllipticLaw.Section4.FockRegularization
public import EllipticLaw.Section4.CStarMatrixEntryMapTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # The same profile and trace-log in the concrete tracial von Neumann algebra -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

variable {κ : Type*} [DecidableEq κ]

instance fockCircularVonNeumann_order : PartialOrder (fockCircularVonNeumannAlgebra κ).toStarSubalgebra :=
  CStarAlgebra.spectralOrder _

instance fockCircularVonNeumann_starOrderedRing : StarOrderedRing (fockCircularVonNeumannAlgebra κ).toStarSubalgebra :=
  CStarAlgebra.spectralOrderedRing _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev FockVonNeumannProfileMatrixAlgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  CStarMatrix ι ι (fockCircularVonNeumannAlgebra (ι × ι)).toStarSubalgebra

def fockProfileVonNeumannEmbedding : FockProfileMatrixAlgebra ι →⋆ₐ[ℂ] FockVonNeumannProfileMatrixAlgebra ι :=
  cstarMatrixEntryMap (fockCircularCStarToVonNeumann (ι × ι))

def fockVonNeumannNormalizedMatrixTrace : FockVonNeumannProfileMatrixAlgebra ι →L[ℂ] ℂ :=
  matrixTraceState (fockCircularVonNeumannState (ι × ι))

theorem fockVonNeumannNormalizedMatrixTrace_one :
    fockVonNeumannNormalizedMatrixTrace (1 : FockVonNeumannProfileMatrixAlgebra ι) = 1 := by
  rw [fockVonNeumannNormalizedMatrixTrace, matrixTraceState_one, fockCircularVonNeumannState_one]

theorem fockVonNeumannNormalizedMatrixTrace_tracial (X Y : FockVonNeumannProfileMatrixAlgebra ι) :
    fockVonNeumannNormalizedMatrixTrace (X * Y) = fockVonNeumannNormalizedMatrixTrace (Y * X) :=
  matrixTraceState_tracial _ fockCircularVonNeumannState_tracial X Y

theorem fockVonNeumannNormalizedMatrixTrace_star_mul_nonneg (X : FockVonNeumannProfileMatrixAlgebra ι) :
    0 ≤ (fockVonNeumannNormalizedMatrixTrace (star X * X)).re :=
  matrixTraceState_star_mul_re_nonneg _ (fockCircularVonNeumannState_star_mul_nonneg (ι × ι)) X

theorem fockVonNeumannNormalizedMatrixTrace_restrict (X : FockProfileMatrixAlgebra ι) :
    fockVonNeumannNormalizedMatrixTrace (fockProfileVonNeumannEmbedding X) = fockNormalizedMatrixTrace X := by
  rw [fockVonNeumannNormalizedMatrixTrace, fockNormalizedMatrixTrace, matrixTraceState_apply, matrixTraceState_apply]
  rfl

theorem fockProfileVonNeumannEmbedding_continuous :
    Continuous (fockProfileVonNeumannEmbedding (ι := ι)) := by
  apply cstarMatrixEntryMap_continuous
  change Continuous (fun T : fockCircularCStarAlgebra (ι × ι) =>
    (⟨(T : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)),
      (fockCircularCStar_le_vonNeumann (ι × ι)) T.property⟩ :
        (fockCircularVonNeumannAlgebra (ι × ι)).toStarSubalgebra))
  exact continuous_subtype_val.subtype_mk _

theorem fockProfileVonNeumannEmbedding_cfc (f : ℝ → ℝ) (X : FockProfileMatrixAlgebra ι)
    (hf : ContinuousOn f (spectrum ℝ X)) (hX : IsSelfAdjoint X) :
    fockProfileVonNeumannEmbedding (cfc f X) = cfc f (fockProfileVonNeumannEmbedding X) :=
  (fockProfileVonNeumannEmbedding (ι := ι)).map_cfc f X hf fockProfileVonNeumannEmbedding_continuous hX
    (hX.map (fockProfileVonNeumannEmbedding (ι := ι)))

theorem fockVonNeumann_cfc_trace (f : ℝ → ℝ) (X : FockProfileMatrixAlgebra ι)
    (hf : ContinuousOn f (spectrum ℝ X)) (hX : IsSelfAdjoint X) :
    fockVonNeumannNormalizedMatrixTrace (cfc f (fockProfileVonNeumannEmbedding X)) =
      fockNormalizedMatrixTrace (cfc f X) := by
  rw [← fockProfileVonNeumannEmbedding_cfc f X hf hX, fockVonNeumannNormalizedMatrixTrace_restrict]

def fockVonNeumannRegularizedLogPotential (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) : ℝ :=
  (fockVonNeumannNormalizedMatrixTrace
    (cfc Real.log (fockProfileVonNeumannEmbedding (fockRegularizedSquaredModulus S a η z)))).re / 2

theorem fockVonNeumannRegularizedLogPotential_eq (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    fockVonNeumannRegularizedLogPotential S a η z = fockRegularizedLogPotential S a η z := by
  unfold fockVonNeumannRegularizedLogPotential fockRegularizedLogPotential
  rw [fockVonNeumann_cfc_trace Real.log _ (fockRegularizedSquaredModulus_log_continuousOn S a hη z)
    (fockRegularizedSquaredModulus_selfAdjoint S a η z)]

end EllipticLaw.Section4
