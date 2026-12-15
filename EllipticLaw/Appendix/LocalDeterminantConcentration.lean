module

public import EllipticLaw.Appendix.NormalizedDeterminantFourthMoment
public import EllipticLaw.Appendix.LocalFourthMoment
public import EllipticLaw.Appendix.FiniteFiberIntegral

/-! # Almost-sure local L1 determinant concentration for the actual matrix law

The full-star small-ball input is explicit. Joint measurability, fourth-moment
integrability, finite-region Holder and summability are all proved here.
No independence between different matrix sizes is assumed.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem normalizedLogDet_joint_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun p : Matrix ι ι ℂ × ℂ => normalizedLogDet p.1 p.2) := by
  have hs : Continuous (fun p : Matrix ι ι ℂ × ℂ => Matrix.scalar ι p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : Matrix ι ι ℂ × ℂ => if i = j then p.2 else 0)
    split_ifs <;> fun_prop
  exact ((hs.sub continuous_fst).matrix_det.measurable.norm.log).div_const _

theorem normalizedLogDet_random_joint_measurable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {X : Ω → Matrix ι ι ℂ} (hX : Measurable X) :
    Measurable (fun p : Ω × ℂ => normalizedLogDet (X p.1) p.2) := by
  have hT : Measurable (fun p : Ω × ℂ => (X p.1, p.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  have hh := (normalizedLogDet_joint_measurable (ι := ι)).comp hT
  simpa only [Function.comp_def] using! hh

theorem normalizedLogDet_canonical_mean_measurable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) :
    Measurable (fun z => ∫ x, normalizedLogDet (reciprocalMatrix P D S x) z ∂sampleMeasure P D n) :=
  (normalizedLogDet_random_joint_measurable
    (reciprocalMatrix_continuous P D S).measurable).stronglyMeasurable.integral_prod_left'.measurable

theorem ae_local_L1_determinant_concentration_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1)))
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ w ∂μ, Tendsto (fun n => ∫ z,
      |normalizedLogDet (X n w) z -
        ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)| ∂ν)
          atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := determinant_normalized_fourth_moment_of_star_smallBall P D A hA hSB
  let G : ℕ → Ω × ℂ → ℝ := fun n p => normalizedLogDet (X n p.1) p.2 -
    ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) p.2 ∂sampleMeasure P D (n + 1)
  have hm (n : ℕ) : Measurable (G n) :=
    (normalizedLogDet_random_joint_measurable (hX n)).sub
      ((normalizedLogDet_canonical_mean_measurable P D (S n)).comp measurable_snd)
  have hp (n : ℕ) (z : ℂ) : Integrable (fun w => G n (w, z) ^ 4) μ ∧
      (∫ w, G n (w, z) ^ 4 ∂μ) ≤ C / (n + 1 : ℝ) ^ 2 := by
    simpa only [G, Nat.cast_add, Nat.cast_one] using!
      hb (n + 1) (by omega) (S n) (hsym n) μ (X n) (hX n) (hlaw n) z
  have hi (n : ℕ) : Integrable (fun p => G n p ^ 4) (μ.prod ν) := by
    have hj := integrable_of_finite_uniform_nonnegative_fibers ν μ
      (((hm n).comp measurable_swap).pow_const 4) (fun p => by positivity)
      (C / (n + 1 : ℝ) ^ 2) (fun z => hp n z)
    simpa only [Function.comp_def] using! hj.1.swap
  exact ae_local_L1_zero_of_fourth_moment_rate μ ν G C hm hi
    (fun n => ae_of_all ν (fun z => (hp n z).2))

theorem ae_integer_disk_determinant_concentration_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (A : ℝ) (hA : 0 ≤ A)
    (hSB : ∀ (n : ℕ) (a : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), a ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun w => starPolynomialEval P D a w / (starPaperM P D a : ℂ)) A (1 / 48))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (hsym : ∀ n i j, S n i j = S n j i)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ =
      Measure.map (reciprocalMatrix P D (S n)) (sampleMeasure P D (n + 1))) :
    ∀ᵐ w ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |normalizedLogDet (X n w) z -
        ∫ x, normalizedLogDet (reciprocalMatrix P D (S n) x) z ∂sampleMeasure P D (n + 1)|)
          atTop (nhds 0) := by
  apply ae_all_iff.mpr
  intro r
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) (r : ℝ))) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) (r : ℝ)).measure_lt_top.ne
  exact ae_local_L1_determinant_concentration_of_star_smallBall P D A hA hSB S hsym μ X hX hlaw _

end EllipticLaw
