module

public import EllipticLaw.Section4.PhasePolynomials
public import EllipticLaw.Appendix.PlanarSpectralPotential

/-! # The actual zeros of the Section 4 polynomial, with algebraic multiplicity -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def zeroMeasure (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) : Measure ℂ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure (phasePolynomial w a Y).roots

theorem phasePolynomial_roots_card (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    (phasePolynomial w a Y).roots.card = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, phasePolynomial_natDegree]

instance zeroMeasure_probability [Nonempty ι] (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) : IsProbabilityMeasure (zeroMeasure w a Y) := by
  constructor
  rw [zeroMeasure, Measure.smul_apply, smul_eq_mul, multisetDiracMeasure_univ, phasePolynomial_roots_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

theorem integral_zeroMeasure (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) (f : ℂ → ℝ) :
    (∫ z, f z ∂zeroMeasure w a Y) = ((phasePolynomial w a Y).roots.map f).sum / Fintype.card ι := by
  rw [zeroMeasure, integral_smul_measure, integral_multisetDiracMeasure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem phasePolynomial_eval_eq_roots_prod (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (z : ℂ) :
    (phasePolynomial w a Y).eval z = ((phasePolynomial w a Y).roots.map (fun v => z - v)).prod :=
  (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (phasePolynomial_monic w a Y) z

theorem normalizedLogPolynomial_eq_zeroMeasure_potential (w : PermutationPhases ι) (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) (z : ℂ) (hz : (phasePolynomial w a Y).eval z ≠ 0) :
    Real.log ‖(phasePolynomial w a Y).eval z‖ / Fintype.card ι =
      ∫ v, Real.log ‖z - v‖ ∂zeroMeasure w a Y := by
  rw [integral_zeroMeasure]
  congr 1
  rw [phasePolynomial_eval_eq_roots_prod, log_norm_multiset_prod]
  · simp only [Multiset.map_map, Function.comp_def]
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hu
    intro he
    have hv0 := (Polynomial.mem_roots (phasePolynomial_monic w a Y).ne_zero).mp hv
    exact hz ((sub_eq_zero.mp he) ▸ hv0)

theorem ae_phasePolynomial_ne_zero (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), (phasePolynomial w a Y).eval z ≠ 0 := by
  classical
  have hh := (phasePolynomial w a Y).roots.toFinset.finite_toSet.countable.ae_notMem (volume : Measure ℂ)
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots (phasePolynomial_monic w a Y).ne_zero).mpr he

theorem ae_normalizedLogPolynomial_eq_zeroMeasure_potential (w : PermutationPhases ι)
    (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), Real.log ‖(phasePolynomial w a Y).eval z‖ / Fintype.card ι =
      ∫ v, Real.log ‖z - v‖ ∂zeroMeasure w a Y := by
  filter_upwards [ae_phasePolynomial_ne_zero w a Y] with z hz
  exact normalizedLogPolynomial_eq_zeroMeasure_potential w a Y z hz

end EllipticLaw.Section4
