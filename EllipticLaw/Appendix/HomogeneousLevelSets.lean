module

public import EllipticLaw.Basic

/-!
# Appendix A.1: nonzero level sets of homogeneous quadratics

Scalar dilation preserves null sets for finite-dimensional Haar measure.
A positive-measure nonzero level set of a homogeneous quadratic would therefore
give uncountably many positive-measure level sets, contradicting sigma finiteness.
-/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

theorem homogeneousQuadratic_levelSet_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [IsAddHaarMeasure μ] [SFinite μ]
    (q : E → ℂ) (hq : Measurable q)
    (hscale : ∀ (r : ℝ) x, q (r • x) = ((r ^ 2 : ℝ) : ℂ) * q x)
    {a : ℂ} (ha : a ≠ 0) : μ {x | q x = a} = 0 := by
  by_contra hn
  let g (r : ℝ) : ℂ := ((r ^ 2 : ℝ) : ℂ) * a
  have hmaps : Set.MapsTo g (Set.Ioi 0) {b : ℂ | 0 < μ {x | q x = b}} := by
    intro r hr
    change 0 < r at hr
    change 0 < μ {x | q x = g r}
    apply pos_iff_ne_zero.mpr
    intro hz
    have hp := (quasiMeasurePreserving_smul μ (ne_of_gt hr)).preimage_null hz
    have heq : (fun x : E => r • x) ⁻¹' {x | q x = g r} = {x | q x = a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hscale, g]
      have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (ne_of_gt hr)
      exact ⟨fun h => mul_left_cancel₀ hr2 h, fun h => congrArg (fun z => ((r ^ 2 : ℝ) : ℂ) * z) h⟩
    rw [heq] at hp
    exact hn hp
  have hinj : Set.InjOn g (Set.Ioi 0) := by
    intro r hr s hs heq
    change 0 < r at hr
    change 0 < s at hs
    have hc : ((r ^ 2 : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := mul_right_cancel₀ ha heq
    have hreal : r ^ 2 = s ^ 2 := Complex.ofReal_injective hc
    exact (sq_eq_sq₀ hr.le hs.le).mp hreal
  have hcount := Measure.countable_meas_level_set_pos (μ := μ) hq
  have hc : (Set.Ioi (0 : ℝ)).Countable := hmaps.countable_of_injOn hinj hcount
  have hv := hc.measure_zero (volume : Measure ℝ)
  simp at hv

end EllipticLaw
