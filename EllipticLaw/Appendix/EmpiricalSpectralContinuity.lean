module

public import EllipticLaw.SpectralPotentialWeakLimit
public import EllipticLaw.Appendix.ExpectedPotentialLocalL2
public import Mathlib.Topology.Sequences

/-! # Weak continuity of the empirical spectrum through logarithmic potentials

This avoids choosing an ordering of roots. Continuous matrix convergence gives
planar almost-everywhere potential convergence; the local square bounds upgrade
it to local L1, and the proved potential-to-measure theorem gives weak continuity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.Elementwise ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem normalizedLogDet_local_square_bound (A : Matrix ι ι ℂ)
    (s : Set ℂ) (hs : volume s≠∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖^2) s) :
    IntegrableOn (fun z => normalizedLogDet A z^2) s ∧
      (∫ z in s, normalizedLogDet A z^2) ≤
        2*Real.pi+2*(∫ z in s, ‖z‖^2)+volume.real s*(2*matrixFrobeniusSq A/Fintype.card ι) := by
  have hh := expected_normalizedLogDet_local_square_bound (Measure.dirac ())
    (fun _ : Unit => A) measurable_const (integrable_const _) s hs hz2
  simpa only [integral_dirac] using! hh

theorem normalizedLogDet_local_L1_tendsto_of_matrix_tendsto
    {X : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} (hX : Tendsto X atTop (nhds A))
    (s : Set ℂ) (hs : volume s≠∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖^2) s) :
    Tendsto (fun n => ∫ z in s, |normalizedLogDet (X n) z-normalizedLogDet A z|)
      atTop (nhds 0) := by
  have hFc : Continuous (fun B : Matrix ι ι ℂ => matrixFrobeniusSq B) := by
    unfold matrixFrobeniusSq
    fun_prop
  obtain ⟨C,hC⟩ := (hFc.continuousAt.tendsto.comp hX).bddAbove_range
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hm (B : Matrix ι ι ℂ) : Measurable (normalizedLogDet B) := by
    have hp : Measurable (fun z : ℂ => (B,z)) := measurable_const.prodMk measurable_id
    have hh := (normalizedLogDet_joint_measurable (ι := ι)).comp hp
    simpa only [Function.comp_def] using! hh
  apply tendsto_L1_of_integral_square_bound (volume.restrict s) _ (normalizedLogDet A)
    (fun n => (hm (X n)).aestronglyMeasurable) (hm A).aestronglyMeasurable
    (2*Real.pi+2*(∫ z in s, ‖z‖^2)+volume.real s*(2*C/Fintype.card ι))
  · intro n
    exact (normalizedLogDet_local_square_bound (X n) s hs hz2).1
  · intro n
    apply (normalizedLogDet_local_square_bound (X n) s hs hz2).2.trans
    gcongr
    exact hC (Set.mem_range_self n)
  · filter_upwards [ae_restrict_of_ae (ae_characteristicDeterminant_ne_zero A)] with z hz
    have hd : Continuous (fun B : Matrix ι ι ℂ => characteristicDeterminant B z) :=
      (continuous_const.sub continuous_id).matrix_det
    have hdet := hd.continuousAt.tendsto.comp hX
    have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).tendsto.comp hdet.norm
    simpa only [normalizedLogDet] using! hlog.div_const (Fintype.card ι:ℝ)

theorem empirical_bounded_test_tendsto_of_matrix_tendsto
    {X : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} (hX : Tendsto X atTop (nhds A))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (X n)) atTop
      (nhds (∫ z, f z ∂empiricalEigenvalueMeasure A)) := by
  apply bounded_test_tendsto_of_local_potentials (fun n => empiricalEigenvalueMeasure (X n))
    (empiricalEigenvalueMeasure A)
    (fun n => empiricalEigenvalueMeasure_exists_ae_norm_bound (X n))
    (empiricalEigenvalueMeasure_exists_ae_norm_bound A)
    (fun n z => empiricalEigenvalueMeasure_integrable (X n) _)
    (fun z => empiricalEigenvalueMeasure_integrable A _)
  intro r
  have hs : volume (Metric.closedBall (0:ℂ) (r:ℝ))≠∞ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖^2) (Metric.closedBall (0:ℂ) (r:ℝ)) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hlim := normalizedLogDet_local_L1_tendsto_of_matrix_tendsto hX _ hs hz2
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_normalizedLogDet_eq_empirical_potential (X n)),
    ae_restrict_of_ae (ae_normalizedLogDet_eq_empirical_potential A)] with z h1 h2
  change |normalizedLogDet (X n) z-normalizedLogDet A z| = _
  rw [h1,h2]
  rfl

theorem continuous_integral_empiricalEigenvalueMeasure (f : BoundedContinuousFunction ℂ ℝ) :
    Continuous (fun A : Matrix ι ι ℂ => ∫ z, f z ∂empiricalEigenvalueMeasure A) := by
  apply continuous_iff_seqContinuous.mpr
  intro X A hX
  exact empirical_bounded_test_tendsto_of_matrix_tendsto hX f

theorem measurable_integral_empiricalEigenvalueMeasure (f : BoundedContinuousFunction ℂ ℝ) :
    Measurable (fun A : Matrix ι ι ℂ => ∫ z, f z ∂empiricalEigenvalueMeasure A) :=
  (continuous_integral_empiricalEigenvalueMeasure f).measurable

end EllipticLaw
