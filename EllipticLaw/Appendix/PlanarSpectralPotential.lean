module

public import EllipticLaw.Appendix.SpectralLogPotential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Planar almost-everywhere identification of empirical logarithmic potentials -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_characteristicDeterminant_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∀ᵐ z ∂(volume : Measure ℂ), characteristicDeterminant A z ≠ 0 := by
  classical
  have hh := A.charpoly.roots.toFinset.finite_toSet.countable.ae_notMem (volume : Measure ℂ)
  filter_upwards [hh] with z hz
  intro hzero
  apply hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  apply (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
  simpa only [characteristicDeterminant, ← Matrix.eval_charpoly] using! hzero

theorem ae_normalizedLogDet_eq_empirical_potential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∀ᵐ z ∂(volume : Measure ℂ),
      normalizedLogDet A z = ∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure A := by
  filter_upwards [ae_characteristicDeterminant_ne_zero A] with z hz
  exact normalizedLogDet_eq_empirical_potential A z hz

theorem ae_empirical_potential_convergence_of_normalizedLogDet
    (M : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (U : ℂ → ℝ)
    (h : ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => normalizedLogDet (M n) z) atTop (nhds (U z))) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => ∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (M n))
        atTop (nhds (U z)) := by
  have hi : ∀ᵐ z ∂(volume : Measure ℂ), ∀ n,
      normalizedLogDet (M n) z = ∫ w, Real.log ‖z - w‖ ∂empiricalEigenvalueMeasure (M n) := by
    rw [ae_all_iff]
    intro n
    exact ae_normalizedLogDet_eq_empirical_potential (M n)
  filter_upwards [h, hi] with z hz hi
  exact hz.congr' (Eventually.of_forall hi)

end EllipticLaw
