module

public import EllipticLaw.Basic

/-!
# Appendix A.3--A.4: null zero sets from polynomial line sections

Fubini exchanges the base point and the line parameter. Translation invariance
then transfers one null translated zero set back to the original zero set.
-/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Polynomial

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem zeroSet_null_of_line_sections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SigmaFinite μ] [IsAddRightInvariant μ]
    (q : E → ℂ) (hq : Measurable q) (v : E)
    (hsections : ∀ x, ∀ᵐ t : ℝ ∂volume, q (x + t • v) ≠ 0) : μ {x | q x = 0} = 0 := by
  have hm : MeasurableSet {p : E × ℝ | q (p.1 + p.2 • v) ≠ 0} := by
    exact (measurableSet_eq_fun (hq.comp (by fun_prop)) measurable_const).compl
  have h := (ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ)) hm).mp
    (Filter.Eventually.of_forall hsections)
  obtain ⟨t, ht⟩ := h.exists
  have hz : μ {x | q (x + t • v) = 0} = 0 := by
    simpa only [ae_iff, not_not] using ht
  have he : (fun x : E => x + t • v) ⁻¹' {x | q x = 0} = {x | q (x + t • v) = 0} := rfl
  rw [← he, measure_preimage_add_right] at hz
  exact hz

theorem polynomial_real_zeroSet_null (p : Polynomial ℂ) (hp : p ≠ 0) :
    (volume : Measure ℝ) {t | p.eval (t : ℂ) = 0} = 0 := by
  have hf := Set.Finite.preimage (f := Complex.ofReal)
    (fun a _ b _ h => Complex.ofReal_injective h) (Polynomial.finite_setOfPred_isRoot hp)
  exact hf.measure_zero (volume : Measure ℝ)

theorem zeroSet_null_of_polynomial_lines
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SigmaFinite μ] [IsAddRightInvariant μ]
    (q : E → ℂ) (hq : Measurable q) (v : E)
    (hlines : ∀ x, ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ t : ℝ, q (x + t • v) = p.eval (t : ℂ)) :
    μ {x | q x = 0} = 0 := by
  apply zeroSet_null_of_line_sections μ q hq v
  intro x
  obtain ⟨p, hp, he⟩ := hlines x
  have hz := polynomial_real_zeroSet_null p hp
  have ha : ∀ᵐ t : ℝ ∂volume, p.eval (t : ℂ) ≠ 0 := by
    simpa only [ae_iff, not_not] using hz
  exact ha.mono (fun t ht => by rw [he t]; exact ht)

end EllipticLaw
