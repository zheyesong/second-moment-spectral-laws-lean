module

public import EllipticLaw.GaussianReduction
public import EllipticLaw.Appendix.DeterminantJensenFromSmallBall

/-! # The Section 3 auxiliary-law limit with its remaining analytic inputs explicit

Proposition 3.1, the second/fourth-moment inequality, and the concentration/Jensen
argument are instantiated with the actual matrix law. The pressure lower bound,
fourth-moment asymptotic upper bound, and full-star small balls remain hypotheses.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ne_zero_of_not_mem_focalSegment (ρ : ℝ) {z : ℂ} (hz : z ∉ focalSegment ρ) : z ≠ 0 := by
  intro hzero
  apply hz
  rw [hzero]
  exact ⟨rfl, by simp only [Complex.zero_re]; nlinarith [Real.sqrt_nonneg ρ],
    by simp only [Complex.zero_re]; positivity⟩

theorem auxiliary_expected_potential_convergence (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (hτ : P.tau = (P.rho : ℂ)) (z : ℂ) (hz : z ∉ focalSegment P.rho)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D a ω / (starPaperM P D a : ℂ)) A (1 / 48))
    (U : ℝ)
    (hLower : AsymptoticLower (fun n =>
      Real.log (matchingPartition (S.S n) (P.rho : ℂ) z) / (n + 1)) (2 * U))
    (hi4 : ∀ n, Integrable (fun ω => ‖characteristicDeterminant
      (reciprocalMatrix P D (S.S n) ω) z‖ ^ 4) (sampleMeasure P D (n + 1)))
    (hFourth : AsymptoticUpper (fun n => Real.log (fourthMoment (sampleMeasure P D (n + 1))
      (reciprocalMatrix P D (S.S n)) z) / (n + 1)) (4 * U)) :
    Tendsto (fun n => ∫ ω, |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z - U|
      ∂sampleMeasure P D (n + 1)) atTop (nhds 0) := by
  let M := fun n => secondMoment (sampleMeasure P D (n + 1)) (reciprocalMatrix P D (S.S n)) z
  let F := fun n => fourthMoment (sampleMeasure P D (n + 1)) (reciprocalMatrix P D (S.S n)) z
  let Z := fun n => matchingPartition (S.S n) (P.rho : ℂ) z
  have hM (n : ℕ) : 0 < M n := by
    apply secondMoment_pos_of_matching_ne_zero P D (S.S n) (S.stochastic n).nonneg
      (S.stochastic n).symmetric
    rw [hτ]
    exact matchingValue_ne_zero_off_focalSegment (S.S n) (S.stochastic n).nonneg
      (S.stochastic n).symmetric (fun i => (S.stochastic n).row_sum i |>.le)
      P.rho (norm_nonneg _) hz Finset.univ
  have hMF (n : ℕ) : M n ^ 2 ≤ F n := secondMoment_sq_le_fourthMoment
    (reciprocalMatrix P D (S.S n)) z
    (determinant_square_integrable P D (S.S n) (S.stochastic n).symmetric z) (hi4 n)
  have hlimits := pressure_and_ratio_of_analytic_inputs hM hMF
    (gaussianReduction P D S hτ z hz) hLower hFourth
  obtain ⟨K, hK, hb⟩ := determinant_pressure_comparison_of_star_smallBall P D A hA hSB
  let e := fun n => ∫ ω, |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z -
    pressure (n + 1) (M n)| ∂sampleMeasure P D (n + 1)
  have he : Tendsto e atTop (nhds 0) := by
    apply jensen_comparison_tendsto (C := K) (fun n => integral_nonneg (fun _ => abs_nonneg _))
      (fun n => ?_) hlimits.2
    have hh := hb (n + 1) (by omega) (S.S n) (S.stochastic n).symmetric z
      (ne_zero_of_not_mem_focalSegment P.rho hz) (hi4 n)
    simpa only [Nat.cast_add, Nat.cast_one] using! hh
  have hp : Tendsto (fun n => |pressure (n + 1) (M n) - U|) atTop (nhds 0) := by
    simpa only [sub_self, abs_zero] using (hlimits.1.sub_const U).abs
  have hbound (n : ℕ) :
      (∫ ω, |normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z - U|
        ∂sampleMeasure P D (n + 1)) ≤ e n + |pressure (n + 1) (M n) - U| := by
    have hi : Integrable (fun ω => normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z)
        (sampleMeasure P D (n + 1)) := by
      simpa only [normalizedLogDet, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using!
        (determinant_log_integrability_off_zero P D (S.S n) (S.stochastic n).symmetric
          (ne_zero_of_not_mem_focalSegment P.rho hz)).2.div_const (n + 1 : ℝ)
    have hh := expected_error_triangle (sampleMeasure P D (n + 1))
      (fun ω => normalizedLogDet (reciprocalMatrix P D (S.S n) ω) z)
      (fun _ => pressure (n + 1) (M n)) U hi (integrable_const _)
    simpa only [integral_const, probReal_univ, one_smul] using! hh
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) hbound
  simpa only [add_zero] using he.add hp

end EllipticLaw
