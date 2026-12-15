module

public import EllipticLaw.Appendix.DensitySublevelBounds

/-! # Appendix A.3: integrate uniform one-dimensional section bounds -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem product_fiber_measure_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite ν] {S : Set (Ω × Ξ)} {A : Set Ω}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hout : S ⊆ A ×ˢ Set.univ)
    {B : ℝ≥0∞} (hsec : ∀ x ∈ A, ν (Prod.mk x ⁻¹' S) ≤ B) :
    μ.prod ν S ≤ μ A * B := by
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => B) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        exact hsec x hx
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hy
          exact hx (hout hy).1
        change ν (Prod.mk x ⁻¹' S) ≤ 0
        rw [he, measure_empty]
    _ = μ A * B := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

def realCoordinateSplit (n : ℕ) (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).trans MeasurableEquiv.prodComm

theorem realCoordinateSplit_measurePreserving (n : ℕ) (i : Fin (n + 1)) :
    MeasurePreserving (realCoordinateSplit n i) volume
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
  have h0 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i
  exact (measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp h0

theorem realCoordinateSplit_symm_apply (n : ℕ) (i : Fin (n + 1)) (x : Fin n → ℝ) (t : ℝ) :
    (realCoordinateSplit n i).symm (x, t) = i.insertNth t x := rfl

end EllipticLaw
