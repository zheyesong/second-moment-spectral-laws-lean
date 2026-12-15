module

public import EllipticLaw.Appendix.RealSubspaceDiagonalLaw
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # Exact matrix-law correspondence for laws on real support subspaces -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev RealSubspaceSampleSpace (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (n : ℕ) :=
  (Fin n → D.support) × (UpperEdge n → P.support)

def realSubspaceSampleMeasure (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (n : ℕ) :
    Measure (RealSubspaceSampleSpace P D n) :=
  (Measure.pi (fun _ : Fin n => D.law)).prod (Measure.pi (fun _ : UpperEdge n => P.law))

instance realSubspaceSampleMeasure_probability
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (n : ℕ) :
    IsProbabilityMeasure (realSubspaceSampleMeasure P D n) := by
  unfold realSubspaceSampleMeasure
  infer_instance

def realSubspaceSampleCoordinates (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) {n : ℕ}
    (ω : RealSubspaceSampleSpace P D n) : SampleSpace P.toPairLaw D.toDiagonalLaw n :=
  (fun i => orthonormalCoordinates D.support (ω.1 i),
    fun e => orthonormalCoordinates P.support (ω.2 e))

theorem realSubspaceSampleCoordinates_measurePreserving
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) (n : ℕ) :
    MeasurePreserving (realSubspaceSampleCoordinates P D)
      (realSubspaceSampleMeasure P D n) (sampleMeasure P.toPairLaw D.toDiagonalLaw n) :=
  (measurePreserving_pi _ _ (fun _ : Fin n => orthonormalCoordinates_measurePreserving D.support D.law)).prod
    (measurePreserving_pi _ _ (fun _ : UpperEdge n => orthonormalCoordinates_measurePreserving P.support P.law))

def realSubspaceReciprocalMatrix (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw)
    {n : ℕ} (S : Profile (Fin n)) (ω : RealSubspaceSampleSpace P D n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (Real.sqrt (S i j):ℂ)*
    if hij : i < j then ((ω.2 ⟨(i,j),hij⟩):ComplexPairSpace) 0
    else if hji : j < i then ((ω.2 ⟨(j,i),hji⟩):ComplexPairSpace) 1
    else (ω.1 i:ℂ)

theorem realSubspaceReciprocalMatrix_coordinates
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) {n : ℕ} (S : Profile (Fin n))
    (ω : RealSubspaceSampleSpace P D n) :
    reciprocalMatrix P.toPairLaw D.toDiagonalLaw S (realSubspaceSampleCoordinates P D ω)=
      realSubspaceReciprocalMatrix P D S ω := by
  ext i j
  simp only [reciprocalMatrix,realSubspaceReciprocalMatrix,realSubspaceSampleCoordinates,
    RealSubspacePairLaw.toPairLaw_U_coordinates,RealSubspacePairLaw.toPairLaw_V_coordinates,
    RealSubspaceDiagonalLaw.toDiagonalLaw_label_coordinates]

theorem realSubspaceReciprocalMatrix_measurable
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Measurable (realSubspaceReciprocalMatrix P D S) := by
  have hh := (reciprocalMatrix_continuous P.toPairLaw D.toDiagonalLaw S).measurable.comp
    (realSubspaceSampleCoordinates_measurePreserving P D n).measurable
  simpa only [Function.comp_def,realSubspaceReciprocalMatrix_coordinates] using! hh

theorem realSubspaceReciprocalMatrix_law
    (P : RealSubspacePairLaw) (D : RealSubspaceDiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Measure.map (realSubspaceReciprocalMatrix P D S) (realSubspaceSampleMeasure P D n)=
      Measure.map (reciprocalMatrix P.toPairLaw D.toDiagonalLaw S)
        (sampleMeasure P.toPairLaw D.toDiagonalLaw n) := by
  have hMP := realSubspaceSampleCoordinates_measurePreserving P D n
  rw [← hMP.map_eq,Measure.map_map
    (reciprocalMatrix_continuous P.toPairLaw D.toDiagonalLaw S).measurable hMP.measurable]
  congr 1
  funext ω
  exact (realSubspaceReciprocalMatrix_coordinates P D S ω).symm

end EllipticLaw
