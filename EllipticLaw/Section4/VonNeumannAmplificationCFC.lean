module
public import EllipticLaw.Section4.VonNeumannAmplificationEquivalence
public import EllipticLaw.Section4.CStarMatrixEntryMapTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # Continuous functional calculus is preserved by the concrete matrix amplification -/
@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
local instance : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing _
variable (A : VonNeumannAlgebra H) [PartialOrder A.toStarSubalgebra] [StarOrderedRing A.toStarSubalgebra]

theorem vonNeumannAmplificationMatrixMap_continuous :
    Continuous (vonNeumannAmplificationMatrixMap (ι := ι) A) := by
  have hEntry := cstarMatrixEntryMap_continuous (ι := ι) A.toStarSubalgebra.subtype continuous_subtype_val
  have h := hilbertMatrixRepresentation_continuous (ι := ι) (H := H) |>.comp hEntry
  exact h.subtype_mk _

theorem vonNeumannAmplificationMatrixMap_cfc (f : ℝ → ℝ) (X : CStarMatrix ι ι A.toStarSubalgebra)
    (hf : ContinuousOn f (spectrum ℝ X)) (hX : IsSelfAdjoint X) :
    vonNeumannAmplificationMatrixMap A (cfc f X) = cfc f (vonNeumannAmplificationMatrixMap A X) :=
  (vonNeumannAmplificationMatrixMap (ι := ι) A).map_cfc f X hf
    (vonNeumannAmplificationMatrixMap_continuous A) hX (hX.map (vonNeumannAmplificationMatrixMap A))

end EllipticLaw.Section4
