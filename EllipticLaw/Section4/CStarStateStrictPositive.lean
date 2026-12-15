module

public import EllipticLaw.Section4.CFCStateSpectralMeasure

/-! # A normalized positive state is strictly positive on positive invertibles -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem normalized_positive_state_map_real_scalar (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1) (r : ℝ) :
    φ (algebraMap ℝ A r) = (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one]
  have hMap := (φ.toContinuousLinearMap.restrictScalars ℝ).map_smul r (1 : A)
  change φ (r • (1 : A)) = r • φ 1 at hMap
  rw [hMap, hOne]
  simp

theorem normalized_positive_state_strictlyPositive_re_pos (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    {X : A} (hX : IsStrictlyPositive X) : 0 < (φ X).re := by
  obtain ⟨r, hr, hLower⟩ := (CFC.exists_pos_algebraMap_le_iff X hX.isSelfAdjoint).mpr
    (fun t ht => hX.spectrum_pos ht)
  have h := (Complex.le_def.mp (φ.mono hLower)).1
  change (φ (algebraMap ℝ A r)).re ≤ (φ X).re at h
  rw [normalized_positive_state_map_real_scalar φ hOne, Complex.ofReal_re] at h
  exact hr.trans_le h

end EllipticLaw.Section4
