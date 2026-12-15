module

public import EllipticLaw.Appendix.UniformApproximationCoordinateBounds

/-! # A common centered-product second moment for the original and approximation laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.coordinateLawFamily_centeredProduct_memLp (P : PairLaw) (m : Option ℕ) :
    MemLp (fun x => P.U x*P.V x-P.tau) 2 (P.coordinateLawFamily m) := by
  cases m with
  | none => exact P.memLp_centeredProduct
  | some n =>
    have h := (P.boundedApproximation n).memLp_centeredProduct
    simpa only [PairLaw.coordinateLawFamily,P.boundedApproximation_dim,P.boundedApproximation_U,P.boundedApproximation_V,P.boundedApproximation_tau] using! h

theorem PairLaw.coordinateLawFamily_centeredProduct_uniform (P : PairLaw) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : Option ℕ,
      (∫ x, ‖P.U x*P.V x-P.tau‖^2 ∂(P.coordinateLawFamily m)) ≤ M := by
  have hb := Metric.isBounded_range_of_tendsto
    (fun n => (P.boundedApproximation n).gamma) P.boundedApproximation_gamma_tendsto
  obtain ⟨R,hR,hbound⟩ := hb.exists_pos_norm_le
  refine ⟨max P.gamma R,P.gamma_nonneg.trans (le_max_left _ _),?_⟩
  intro m
  cases m with
  | none => exact le_max_left _ _
  | some n =>
    have hh := hbound ((P.boundedApproximation n).gamma) ⟨n,rfl⟩
    have hle : (P.boundedApproximation n).gamma ≤ R := (Real.le_norm_self _).trans hh
    have he : (∫ x, ‖P.U x*P.V x-P.tau‖^2 ∂(P.coordinateLawFamily (some n))) =
        (P.boundedApproximation n).gamma := by
      simp only [PairLaw.coordinateLawFamily,PairLaw.gamma,P.boundedApproximation_dim,P.boundedApproximation_U,P.boundedApproximation_V,P.boundedApproximation_tau]
    rw [he]
    exact hle.trans (le_max_right _ _)

end EllipticLaw
