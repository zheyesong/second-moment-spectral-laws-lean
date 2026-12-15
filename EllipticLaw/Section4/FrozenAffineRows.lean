module

public import EllipticLaw.Section4.IndependentLogIntegrability
public import EllipticLaw.Appendix.FutureAveragingGeometry

/-! # Fixing any initial rows preserves affine row structure -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem IsAffineInRows.of_fixedPrefix {n : ℕ} {ι : Type*} [Fintype ι]
    {F : (Fin n → ι → ℂ) → ℂ} (hF : IsAffineInRows F) (k : ℕ) (x : Fin n → ι → ℂ) :
    IsAffineInRows (fun y => F (fixedPrefix k x y)) := by
  intro i y
  by_cases hi : i.val < k
  · refine ⟨F (fixedPrefix k x y), fun _ => 0, ?_⟩
    intro z
    have he : fixedPrefix k x (Function.update y i z) = fixedPrefix k x y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [fixedPrefix, hi]
      · simp only [fixedPrefix, Function.update_of_ne hj]
    change F (fixedPrefix k x (Function.update y i z)) = F (fixedPrefix k x y) + rowLinearForm (fun _ => 0) z
    rw [he]
    simp [rowLinearForm]
  · obtain ⟨a, b, hb⟩ := hF i (fixedPrefix k x y)
    change ∀ z, F (Function.update (fixedPrefix k x y) i z) = a + rowLinearForm b z at hb
    refine ⟨a, b, fun z => ?_⟩
    change F (fixedPrefix k x (Function.update y i z)) = _
    rw [fixedPrefix_update_future k x y i (le_of_not_gt hi)]
    exact hb z

theorem row_affine_fixedPrefix_log_integrable (L : EntryLaw) {n : ℕ} {ι : Type*} [Fintype ι]
    {F : (Fin n → ι → ℂ) → ℂ} (hF : Measurable F) (hAffine : IsAffineInRows F)
    (k : ℕ) (x : Fin n → ι → ℂ) :
    Integrable (fun y => Real.log ‖F (fixedPrefix k x y)‖) (Measure.pi (fun _ : Fin n => rowMeasure L.toCenteredUnitLaw ι)) :=
  row_affine_log_integrable L (hF.comp ((fixedPrefix_measurable k).comp (measurable_const.prodMk measurable_id)))
    (hAffine.of_fixedPrefix k x)

end EllipticLaw.Section4
