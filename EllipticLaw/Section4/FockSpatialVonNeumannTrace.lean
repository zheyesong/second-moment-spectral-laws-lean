module
public import EllipticLaw.Section4.VonNeumannAmplificationCFC
public import EllipticLaw.Section4.FockVonNeumannMatrixTrace

/-! # A faithful normal tracial state on the literal finite Hilbert-space amplification -/
@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev FockSpatialProfileHilbert (ι : Type*) [Fintype ι] :=
  FiniteHilbertSum ι (CircularFockSpace (ι × ι))

def fockSpatialProfileVonNeumann (ι : Type*) [Fintype ι] [DecidableEq ι] :
    VonNeumannAlgebra (FockSpatialProfileHilbert ι) :=
  vonNeumannFiniteAmplification (fockCircularVonNeumannAlgebra (ι × ι))

def fockSpatialMatrixEmbedding : FockVonNeumannProfileMatrixAlgebra ι →⋆ₐ[ℂ]
    (fockSpatialProfileVonNeumann ι).toStarSubalgebra :=
  vonNeumannAmplificationMatrixMap (fockCircularVonNeumannAlgebra (ι × ι))

def fockSpatialAmbientTrace : (FockSpatialProfileHilbert ι →L[ℂ] FockSpatialProfileHilbert ι) →L[ℂ] ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i : ι,
    (innerSL ℂ (hilbertCoordinateEmbedding i (fockVacuum (α := (ι × ι) × Bool)))).comp
      (ContinuousLinearMap.apply ℂ (FockSpatialProfileHilbert ι)
        (hilbertCoordinateEmbedding i (fockVacuum (α := (ι × ι) × Bool))))

def fockSpatialMatrixTrace : (fockSpatialProfileVonNeumann ι).toStarSubalgebra →L[ℂ] ℂ :=
  fockSpatialAmbientTrace.comp
    (fockSpatialProfileVonNeumann ι).toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL

theorem fockSpatialAmbientTrace_apply (T : FockSpatialProfileHilbert ι →L[ℂ] FockSpatialProfileHilbert ι) :
    fockSpatialAmbientTrace T = (Fintype.card ι : ℂ)⁻¹ * ∑ i : ι,
      inner ℂ (hilbertCoordinateEmbedding i fockVacuum) (T (hilbertCoordinateEmbedding i fockVacuum)) := by
  simp only [fockSpatialAmbientTrace, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul]

theorem fockSpatialMatrixTrace_embedding (X : FockVonNeumannProfileMatrixAlgebra ι) :
    fockSpatialMatrixTrace (fockSpatialMatrixEmbedding X) = fockVonNeumannNormalizedMatrixTrace X := by
  rw [fockSpatialMatrixTrace, ContinuousLinearMap.comp_apply, fockSpatialAmbientTrace_apply,
    fockVonNeumannNormalizedMatrixTrace, matrixTraceState_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hilbertCoordinateEmbedding_inner]
  change inner ℂ fockVacuum
      (((fockSpatialMatrixEmbedding X : FockSpatialProfileHilbert ι →L[ℂ] FockSpatialProfileHilbert ι)
        (hilbertCoordinateEmbedding i fockVacuum)) i) =
    inner ℂ fockVacuum ((X i i : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι)) fockVacuum)
  exact congrArg (fun V : CircularFockSpace (ι × ι) →L[ℂ] CircularFockSpace (ι × ι) =>
    inner ℂ fockVacuum (V fockVacuum)) (vonNeumannAmplificationMatrixMap_entry _ X i i)

theorem fockSpatialMatrixEmbedding_bijective : Function.Bijective (fockSpatialMatrixEmbedding (ι := ι)) :=
  vonNeumannAmplificationMatrixMap_bijective _

theorem fockSpatialMatrixTrace_one :
    fockSpatialMatrixTrace (1 : (fockSpatialProfileVonNeumann ι).toStarSubalgebra) = 1 := by
  rw [← map_one (fockSpatialMatrixEmbedding (ι := ι)), fockSpatialMatrixTrace_embedding,
    fockVonNeumannNormalizedMatrixTrace_one]

theorem fockSpatialMatrixTrace_tracial (T U : (fockSpatialProfileVonNeumann ι).toStarSubalgebra) :
    fockSpatialMatrixTrace (T * U) = fockSpatialMatrixTrace (U * T) := by
  obtain ⟨X, rfl⟩ := fockSpatialMatrixEmbedding_bijective.surjective T
  obtain ⟨Y, rfl⟩ := fockSpatialMatrixEmbedding_bijective.surjective U
  rw [← map_mul, ← map_mul, fockSpatialMatrixTrace_embedding, fockSpatialMatrixTrace_embedding]
  exact fockVonNeumannNormalizedMatrixTrace_tracial X Y

theorem fockSpatialMatrixTrace_star_mul_nonneg (T : (fockSpatialProfileVonNeumann ι).toStarSubalgebra) :
    0 ≤ (fockSpatialMatrixTrace (star T * T)).re := by
  obtain ⟨X, rfl⟩ := fockSpatialMatrixEmbedding_bijective.surjective T
  rw [← map_star, ← map_mul, fockSpatialMatrixTrace_embedding]
  exact fockVonNeumannNormalizedMatrixTrace_star_mul_nonneg X

theorem fockSpatialMatrixTrace_faithful (T : (fockSpatialProfileVonNeumann ι).toStarSubalgebra)
    (hT : fockSpatialMatrixTrace (star T * T) = 0) : T = 0 := by
  obtain ⟨X, rfl⟩ := fockSpatialMatrixEmbedding_bijective.surjective T
  rw [← map_star, ← map_mul, fockSpatialMatrixTrace_embedding] at hT
  rw [fockVonNeumannNormalizedMatrixTrace_faithful X hT, map_zero]

theorem fockSpatialAmbientTrace_wot_continuous :
    Continuous (fun T : FockSpatialProfileHilbert ι →WOT[ℂ] FockSpatialProfileHilbert ι =>
      fockSpatialAmbientTrace T.toCLM) := by
  simp_rw [fockSpatialAmbientTrace_apply]
  apply Continuous.const_mul
  apply continuous_finset_sum
  intro i _
  exact (ContinuousLinearMapWOT.continuous_iff.mp continuous_id)
    (hilbertCoordinateEmbedding i fockVacuum) (hilbertCoordinateEmbedding i fockVacuum)

end EllipticLaw.Section4
