module

public import EllipticLaw.Section4.CFCLogRegularization

/-! # Genuine invertibility of positive scalar regularization -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem positive_scalar_shift_isUnit {X : A} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s) :
    IsUnit (X + s • (1 : A)) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← cfc_positive_scalar_shift X hX.isSelfAdjoint s]
  apply (isUnit_cfc_iff (fun t : ℝ => t + s) X (continuousOn_id.add continuousOn_const) hX.isSelfAdjoint).mpr
  intro t ht
  exact (positive_spectrum_shift_pos hX hs ht).ne'

end EllipticLaw.Section4
