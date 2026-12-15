module

public import EllipticLaw.Section5.FiniteRadialNecessity
public import EllipticLaw.Section4.RadialPressureWeakConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Passing the radial necessity conditions to weak limits -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem uniform_log_tails_of_common_norm_bound (μ : ℕ → ProbabilityMeasure ℂ) {B : ℝ}
    (hBound : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ B) :
    UniformLogarithmicTails (fun n => (μ n : Measure ℂ)) := by
  intro η hη
  refine ⟨max 1 B, le_max_left _ _, Eventually.of_forall (fun n => ?_)⟩
  have he : (fun z => logarithmicTailKernel (max 1 B) z) =ᵐ[(μ n : Measure ℂ)] fun _ => 0 := by
    filter_upwards [hBound n] with z hz
    exact logarithmicTailKernel_eq_zero (hz.trans (le_max_right _ _))
  rw [integral_congr_ae he, integral_zero]
  exact hη

theorem weak_limit_common_norm_bound (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) {B : ℝ}
    (hBound : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ B) :
    ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ B := by
  let E := Metric.closedBall (0 : ℂ) B
  have hE : IsClosed E := Metric.isClosed_closedBall
  have hMass (n : ℕ) : (μ n : Measure ℂ) E = 1 := by
    apply (mem_ae_iff_prob_eq_one hE.measurableSet).mp
    change ∀ᵐ z ∂(μ n : Measure ℂ), z ∈ E
    filter_upwards [hBound n] with z hz
    simpa only [E, Metric.mem_closedBall, dist_zero_right] using hz
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hE
  simp only [hMass, limsup_const] at hh
  have he : (ν : Measure ℂ) E = 1 := le_antisymm prob_le_one hh
  have ha := (mem_ae_iff_prob_eq_one hE.measurableSet).mpr he
  change ∀ᵐ z ∂(ν : Measure ℂ), z ∈ E at ha
  filter_upwards [ha] with z hz
  simpa only [E, Metric.mem_closedBall, dist_zero_right] using hz

theorem concaveOn_of_pointwise_tendsto (D : Set ℝ) (hD : Convex ℝ D)
    (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (hf : ∀ n, ConcaveOn ℝ D (f n))
    (hLimit : ∀ x ∈ D, Tendsto (fun n => f n x) atTop (nhds (F x))) :
    ConcaveOn ℝ D F := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := hD hx hy ha hb hab
  apply le_of_tendsto_of_tendsto
    (((hLimit x hx).const_mul a).add ((hLimit y hy).const_mul b)) (hLimit _ hm)
  exact Eventually.of_forall (fun n => (hf n).2 hx hy ha hb hab)

theorem radial_necessity_of_weak_limit (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) {B : ℝ}
    (hRot : ∀ n, RotationInvariant (μ n : Measure ℂ))
    (hBound : ∀ n, ∀ᵐ z ∂(μ n : Measure ℂ), ‖z‖ ≤ B)
    (hConcave : ∀ n, ConcaveOn ℝ (Set.Ioi 0) (fun q => radialLogPressure (μ n) (Real.log q))) :
    RotationInvariant (ν : Measure ℂ) ∧
      (∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ B) ∧
      AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Set.Ioi 0) := by
  have hν := weak_limit_common_norm_bound μ ν hWeak hBound
  have hLog (n : ℕ) := compact_log_norm_square_integrable (μ n : Measure ℂ) (hBound n)
  have hTail := uniform_log_tails_of_common_norm_bound μ hBound
  refine ⟨rotationInvariant_of_weak_tendsto μ ν hRot hWeak, hν, ?_⟩
  apply radial_ratio_antitone_of_squared_potential_concave _ (compact_log_norm_square_integrable _ hν)
  apply concaveOn_of_pointwise_tendsto (Set.Ioi 0) (convex_Ioi 0)
    (fun n q => radialLogPressure (μ n) (Real.log q)) _ hConcave
  intro q _
  exact radialLogPressure_tendsto_of_weak μ ν hWeak hRot hLog hTail (Real.log q)

theorem theorem53_brown_subsequential_necessity (S : GeneralProfileSequence)
    {M : ℝ} (hM : 0 < M) (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M)
    (k : ℕ → ℕ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto (fun n => fockBrownMeasure (S.S (k n)) (S.nonneg (k n)) (fun _ => 0)) atTop (nhds ν)) :
    RotationInvariant (ν : Measure ℂ) ∧
      (∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ Real.sqrt M) ∧
      AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Set.Ioi 0) :=
  radial_necessity_of_weak_limit _ ν hWeak
    (fun n => fockBrownMeasure_zeroField_rotationInvariant _ _)
    (fun n => fockBrown_ae_norm_le_sqrt_of_row_bound _ _ hM (hRows (k n)))
    (fun n => fockBrown_squaredRadiusPotential_concave _ _)

end EllipticLaw.Section5
