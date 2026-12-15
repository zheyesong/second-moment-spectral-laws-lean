module
public import EllipticLaw.Section4.FockSpatialVonNeumannTrace

/-! # Positivity of the literal spatial trace in the complex scalar order -/
@[expose] public section
noncomputable section
open scoped ComplexOrder
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockSpatialMatrixTrace_star_mul_nonneg_complex
    (T : (fockSpatialProfileVonNeumann ι).toStarSubalgebra) :
    0 ≤ fockSpatialMatrixTrace (star T * T) := by
  obtain ⟨X, rfl⟩ := fockSpatialMatrixEmbedding_bijective.surjective T
  rw [← map_star, ← map_mul, fockSpatialMatrixTrace_embedding]
  exact (fockVonNeumannPositiveMatrixTrace (ι := ι)).map_nonneg (star_mul_self_nonneg X)

end EllipticLaw.Section4
