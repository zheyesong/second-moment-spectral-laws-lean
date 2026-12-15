module

public import EllipticLaw.Appendix.MatchingDerivative
public import EllipticLaw.Appendix.MatchingRootBounds
public import EllipticLaw.Appendix.SpectralLogPotential

/-! # The actual matching-root measure and its Cauchy transform

All roots retain their algebraic multiplicities. The derivative identity gives
an exact finite expression by vertex-deletion ratios, before any limit argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem multisetDiracMeasure_integrable_vector {E : Type*} [NormedAddCommGroup E]
    (s : Multiset ℂ) (f : ℂ → E) : Integrable f (multisetDiracMeasure s) := by
  induction s using Multiset.induction_on with
  | empty => rw [multisetDiracMeasure_zero]; exact integrable_zero_measure
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, integrable_add_measure]
    exact ⟨integrable_dirac (by finiteness), ih⟩

theorem integral_multisetDiracMeasure_vector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Multiset ℂ) (f : ℂ → E) :
    (∫ z, f z ∂multisetDiracMeasure s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetDiracMeasure_zero]
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, integral_add_measure (integrable_dirac (by finiteness))
      (multisetDiracMeasure_integrable_vector s f), integral_dirac, ih]
    simp

theorem ae_multisetDiracMeasure_of_mem (s : Multiset ℂ) {p : ℂ → Prop}
    (h : ∀ z ∈ s, p z) : ∀ᵐ z ∂multisetDiracMeasure s, p z := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetDiracMeasure_zero]
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, ae_add_measure_iff]
    refine ⟨?_, ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))⟩
    simpa only [ae_dirac_eq, Filter.eventually_pure] using! h z (Multiset.mem_cons_self z s)

variable {ι : Type*} [LinearOrder ι]

def matchingRootMeasure (S : Profile ι) (τ : ℂ) (J : Finset ι) : Measure ℂ :=
  (J.card : ℝ≥0∞)⁻¹ • multisetDiracMeasure (matchingPolynomial S τ J).roots

theorem matchingPolynomial_roots_card (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    (matchingPolynomial S τ J).roots.card = J.card := by
  rw [IsAlgClosed.card_roots_eq_natDegree, matchingPolynomial_natDegree]

theorem matchingRootMeasure_probability (S : Profile ι) (τ : ℂ) {J : Finset ι} (hJ : J.Nonempty) :
    IsProbabilityMeasure (matchingRootMeasure S τ J) := by
  constructor
  rw [matchingRootMeasure, Measure.smul_apply, smul_eq_mul, multisetDiracMeasure_univ,
    matchingPolynomial_roots_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hJ.card_pos.ne') (by finiteness)

theorem matchingRootMeasure_integrable {E : Type*} [NormedAddCommGroup E]
    (S : Profile ι) (τ : ℂ) (J : Finset ι) (f : ℂ → E) :
    Integrable f (matchingRootMeasure S τ J) := by
  classical
  by_cases hJ : J.Nonempty
  · exact (multisetDiracMeasure_integrable_vector _ f).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hJ.card_pos.ne'))
  · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    subst J
    simp [matchingRootMeasure, multisetDiracMeasure_zero]

theorem integral_matchingRootMeasure_real (S : Profile ι) (τ : ℂ) (J : Finset ι) (f : ℂ → ℝ) :
    (∫ z, f z ∂matchingRootMeasure S τ J) =
      ((matchingPolynomial S τ J).roots.map f).sum / J.card := by
  rw [matchingRootMeasure, integral_smul_measure, integral_multisetDiracMeasure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem integral_matchingRootMeasure_complex (S : Profile ι) (τ : ℂ) (J : Finset ι) (f : ℂ → ℂ) :
    (∫ z, f z ∂matchingRootMeasure S τ J) =
      ((matchingPolynomial S τ J).roots.map f).sum / (J.card : ℂ) := by
  rw [matchingRootMeasure, integral_smul_measure, integral_multisetDiracMeasure_vector]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

theorem matchingRootMeasure_cauchyTransform (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (z : ℂ) (hz : matchingValue S τ J z ≠ 0) :
    (∫ w, 1 / (z - w) ∂matchingRootMeasure S τ J) =
      (∑ i ∈ J, matchingValue S τ (J.erase i) z / matchingValue S τ J z) / (J.card : ℂ) := by
  rw [integral_matchingRootMeasure_complex]
  have he := (IsAlgClosed.splits (matchingPolynomial S τ J)).eval_derivative_div_eval_of_ne_zero hz
  rw [← he, matchingPolynomial_derivative, Polynomial.eval_finsetSum, Finset.sum_div]

theorem matchingRootMeasure_logPotential (S : Profile ι) (τ : ℂ) (J : Finset ι)
    (z : ℂ) (hz : matchingValue S τ J z ≠ 0) :
    (∫ w, Real.log ‖z - w‖ ∂matchingRootMeasure S τ J) =
      Real.log ‖matchingValue S τ J z‖ / J.card := by
  rw [integral_matchingRootMeasure_real]
  have hp := (IsAlgClosed.splits (matchingPolynomial S τ J)).eval_eq_prod_roots_of_monic
    (matchingPolynomial_monic S τ J) z
  have hn (w : ℂ) (hw : w ∈ (matchingPolynomial S τ J).roots) : z - w ≠ 0 := by
    intro he
    have heq : z = w := sub_eq_zero.mp he
    apply hz
    exact heq ▸ (Polynomial.mem_roots (matchingPolynomial_monic S τ J).ne_zero).mp hw
  rw [matchingValue, hp, log_norm_multiset_prod]
  · simp only [Multiset.map_map, Function.comp_def]
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hu
    exact hn w hw

variable [Fintype ι]

theorem ae_matchingRootMeasure_mem_focalSegment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (J : Finset ι) :
    ∀ᵐ z ∂matchingRootMeasure S (ρ : ℂ) J, z ∈ focalSegment ρ := by
  apply Measure.ae_smul_measure
  apply ae_multisetDiracMeasure_of_mem
  intro z hz
  apply matchingValue_root_in_focalSegment S hS hsym hrow ρ hρ J
  exact (Polynomial.mem_roots (matchingPolynomial_monic S (ρ : ℂ) J).ne_zero).mp hz

end EllipticLaw
