module

public import EllipticLaw.Appendix.MatchingRootMomentConvergence
public import EllipticLaw.Appendix.SemicircleMoments

/-! # Real matching-root measures and their moments

The real-part pushforward is supported on the same focal interval. Root reality
identifies its ordinary moments with the exact complex-root moment formulas.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [LinearOrder ι]

instance matchingRootMeasure_finite (S : Profile ι) (τ : ℂ) (J : Finset ι) :
    IsFiniteMeasure (matchingRootMeasure S τ J) := by
  classical
  by_cases hJ : J.Nonempty
  · have := matchingRootMeasure_probability S τ hJ
    infer_instance
  · have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    subst J
    have hz : matchingRootMeasure S τ ∅ = 0 := by
      simp [matchingRootMeasure, multisetDiracMeasure]
    rw [hz]
    infer_instance

def matchingRealRootMeasure (S : Profile ι) (ρ : ℝ) (J : Finset ι) : Measure ℝ :=
  Measure.map Complex.re (matchingRootMeasure S (ρ : ℂ) J)

instance matchingRealRootMeasure_finite (S : Profile ι) (ρ : ℝ) (J : Finset ι) :
    IsFiniteMeasure (matchingRealRootMeasure S ρ J) := by
  unfold matchingRealRootMeasure
  infer_instance

theorem matchingRealRootMeasure_probability (S : Profile ι) (ρ : ℝ) {J : Finset ι} (hJ : J.Nonempty) :
    IsProbabilityMeasure (matchingRealRootMeasure S ρ J) := by
  have := matchingRootMeasure_probability S (ρ : ℂ) hJ
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem matchingRealRootMeasure_power_integrable (S : Profile ι) (ρ : ℝ) (J : Finset ι) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (matchingRealRootMeasure S ρ J) := by
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  exact matchingRootMeasure_integrable S (ρ : ℂ) J _

variable [Fintype ι]

theorem ae_matchingRealRootMeasure_abs_le (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (J : Finset ι) :
    ∀ᵐ x ∂matchingRealRootMeasure S ρ J, |x| ≤ 2 * Real.sqrt ρ := by
  apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_id.abs measurable_const)).mpr
  filter_upwards [ae_matchingRootMeasure_mem_focalSegment S hS hsym hrow ρ hρ J] with z hz
  exact abs_le.mpr hz.2

theorem integral_matchingRealRootMeasure_power (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (J : Finset ι) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂matchingRealRootMeasure S ρ J) =
      (∫ z : ℂ, z ^ k ∂matchingRootMeasure S (ρ : ℂ) J).re := by
  rw [matchingRealRootMeasure, integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ z : ℂ, z.re ^ k ∂matchingRootMeasure S (ρ : ℂ) J) =
      ∫ z : ℂ, (z ^ k).re ∂matchingRootMeasure S (ρ : ℂ) J := by
    apply integral_congr_ae
    filter_upwards [ae_matchingRootMeasure_mem_focalSegment S hS hsym hrow ρ hρ J] with z hz
    have hr : (z.re : ℂ) = z := by
      apply Complex.ext
      · rfl
      · exact hz.1.symm
    have hp : (z ^ k).re = z.re ^ k := by
      calc
        _ = ((z.re : ℂ) ^ k).re := by rw [hr]
        _ = _ := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact hp.symm
  rw [he]
  exact integral_re (matchingRootMeasure_integrable S (ρ : ℂ) J (fun z => z ^ k))

theorem matchingRealRootMeasure_even_moment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (J : Finset ι) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k) ∂matchingRealRootMeasure S ρ J) =
      (∑ i ∈ J, matchingCavityMoment S ρ J i k) / J.card := by
  rw [integral_matchingRealRootMeasure_power S hS hsym hrow hρ,
    matchingRootMeasure_even_moment, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

theorem matchingRealRootMeasure_odd_moment (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (J : Finset ι) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k + 1) ∂matchingRealRootMeasure S ρ J) = 0 := by
  rw [integral_matchingRealRootMeasure_power S hS hsym hrow hρ,
    matchingRootMeasure_odd_moment, Complex.zero_re]

end EllipticLaw
