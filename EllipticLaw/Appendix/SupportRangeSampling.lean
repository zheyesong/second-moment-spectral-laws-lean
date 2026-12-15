module

public import EllipticLaw.Appendix.CoordinateLawSupportRange
public import EllipticLaw.Appendix.RealSubspaceSampling

/-! # Sampling equivalence in both directions between the two input models -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coordinateSamplesToRealSupports (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (ω : SampleSpace P D n) : RealSubspaceSampleSpace P.toRealSubspaceLaw D.toRealSubspaceLaw n :=
  (fun i => D.ambientSupportEquiv (ω.1 i),fun e => P.ambientSupportEquiv (ω.2 e))

theorem coordinateSamplesToRealSupports_measurePreserving (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    MeasurePreserving (coordinateSamplesToRealSupports P D) (sampleMeasure P D n)
      (realSubspaceSampleMeasure P.toRealSubspaceLaw D.toRealSubspaceLaw n) :=
  (measurePreserving_pi _ _ (fun _ : Fin n => D.ambientSupportEquiv_measurePreserving)).prod
    (measurePreserving_pi _ _ (fun _ : UpperEdge n => P.ambientSupportEquiv_measurePreserving))

theorem reciprocalMatrix_supportRange_samples (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (ω : SampleSpace P D n) :
    realSubspaceReciprocalMatrix P.toRealSubspaceLaw D.toRealSubspaceLaw S
      (coordinateSamplesToRealSupports P D ω)=reciprocalMatrix P D S ω := rfl

theorem reciprocalMatrix_supportRange_law (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Measure.map (realSubspaceReciprocalMatrix P.toRealSubspaceLaw D.toRealSubspaceLaw S)
      (realSubspaceSampleMeasure P.toRealSubspaceLaw D.toRealSubspaceLaw n)=
        Measure.map (reciprocalMatrix P D S) (sampleMeasure P D n) := by
  have hMP := coordinateSamplesToRealSupports_measurePreserving P D n
  rw [← hMP.map_eq,Measure.map_map
    (realSubspaceReciprocalMatrix_measurable P.toRealSubspaceLaw D.toRealSubspaceLaw S) hMP.measurable]
  rfl

theorem reciprocalMatrix_coordinate_roundTrip_law (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) :
    Measure.map (reciprocalMatrix P.toRealSubspaceLaw.toPairLaw D.toRealSubspaceLaw.toDiagonalLaw S)
      (sampleMeasure P.toRealSubspaceLaw.toPairLaw D.toRealSubspaceLaw.toDiagonalLaw n)=
        Measure.map (reciprocalMatrix P D S) (sampleMeasure P D n) :=
  (realSubspaceReciprocalMatrix_law P.toRealSubspaceLaw D.toRealSubspaceLaw S).symm.trans
    (reciprocalMatrix_supportRange_law P D S)

theorem PairLaw.coordinate_roundTrip_tau (P : PairLaw) : P.toRealSubspaceLaw.toPairLaw.tau=P.tau := by
  rw [RealSubspacePairLaw.toPairLaw_tau,PairLaw.toRealSubspaceLaw_tau]

theorem PairLaw.coordinate_roundTrip_kappa (P : PairLaw) : P.toRealSubspaceLaw.toPairLaw.kappa=P.kappa := by
  rw [RealSubspacePairLaw.toPairLaw_kappa,PairLaw.toRealSubspaceLaw_kappa]

theorem realSubspaceReciprocalMatrix_roundTrip_law
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Measure.map (realSubspaceReciprocalMatrix P.toPairLaw.toRealSubspaceLaw D.toDiagonalLaw.toRealSubspaceLaw S)
      (realSubspaceSampleMeasure P.toPairLaw.toRealSubspaceLaw D.toDiagonalLaw.toRealSubspaceLaw n)=
        Measure.map (realSubspaceReciprocalMatrix P D S) (realSubspaceSampleMeasure P D n) :=
  (reciprocalMatrix_supportRange_law P.toPairLaw D.toDiagonalLaw S).trans
    (realSubspaceReciprocalMatrix_law P D S).symm

theorem RealSubspacePairLaw.toPairLaw_ambientEmbedding (P : RealSubspacePairLaw)
    (x : Coordinates P.toPairLaw.dim) :
    P.toPairLaw.ambientEmbedding x=((orthonormalCoordinates P.support).symm x:ComplexPairSpace) := by
  ext i
  fin_cases i <;> rfl

theorem RealSubspacePairLaw.toPairLaw_ambientSupport (P : RealSubspacePairLaw) :
    P.toPairLaw.ambientSupport=P.support := by
  ext v
  change (∃ x, P.toPairLaw.ambientEmbedding x=v) ↔ v∈P.support
  constructor
  · rintro ⟨x,rfl⟩
    rw [P.toPairLaw_ambientEmbedding]
    exact ((orthonormalCoordinates P.support).symm x).property
  · intro hv
    refine ⟨orthonormalCoordinates P.support ⟨v,hv⟩,?_⟩
    rw [P.toPairLaw_ambientEmbedding,(orthonormalCoordinates P.support).symm_apply_apply]

theorem RealSubspaceDiagonalLaw.toDiagonalLaw_ambientSupport (D : RealSubspaceDiagonalLaw) :
    D.toDiagonalLaw.ambientSupport=D.support := by
  ext v
  change (∃ x, D.toDiagonalLaw.label x=v) ↔ v∈D.support
  constructor
  · rintro ⟨x,rfl⟩
    exact ((orthonormalCoordinates D.support).symm x).property
  · intro hv
    refine ⟨orthonormalCoordinates D.support ⟨v,hv⟩,?_⟩
    exact D.toDiagonalLaw_label_coordinates ⟨v,hv⟩

end EllipticLaw
