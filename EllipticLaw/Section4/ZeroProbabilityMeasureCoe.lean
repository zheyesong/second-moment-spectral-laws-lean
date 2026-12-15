module
public import EllipticLaw.Section4.ZeroMeasureContinuity

/-! # The bundled zero probability law has the original zero counting measure -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section4
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem zeroProbabilityMeasure_coe (w : PermutationPhases ι) (a : ι → ℂ) (X : Matrix ι ι ℂ) :
    (zeroProbabilityMeasure w a X : Measure ℂ) = zeroMeasure w a X := rfl
end EllipticLaw.Section4
