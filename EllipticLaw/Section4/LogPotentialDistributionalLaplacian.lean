module

public import EllipticLaw.Section4.PlanarDistributionLaplacian
public import EllipticLaw.Section4.LogPotentialLaplacianPairing

/-! # The literal distribution equality Delta U_nu = 2*pi*nu -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff Distributions

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def planeFunctionDistribution (f : ℂ → ℝ) : PlaneDistribution :=
  Distribution.ofFun (⊤ : TopologicalSpace.Opens ℂ) f (volume : Measure ℂ) ⊤

def planeMeasureDistribution (ν : Measure ℂ) : PlaneDistribution :=
  Distribution.ofFun (⊤ : TopologicalSpace.Opens ℂ) (fun _ : ℂ => (1 : ℝ)) ν ⊤

theorem planeFunctionDistribution_apply (f : ℂ → ℝ)
    (hi : LocallyIntegrableOn f (Set.univ : Set ℂ) (volume : Measure ℂ)) (φ : PlaneTestFunction) :
    planeFunctionDistribution f φ = ∫ z : ℂ, f z * φ z := by
  unfold planeFunctionDistribution
  rw [Distribution.ofFun_apply hi]
  simp only [smul_eq_mul, mul_comm]

theorem planeMeasureDistribution_apply (ν : Measure ℂ) [IsProbabilityMeasure ν] (φ : PlaneTestFunction) :
    planeMeasureDistribution ν φ = ∫ z, φ z ∂ν := by
  have hi : LocallyIntegrableOn (fun _ : ℂ => (1 : ℝ)) (Set.univ : Set ℂ) ν :=
    (integrable_const (1 : ℝ)).locallyIntegrable.locallyIntegrableOn _
  unfold planeMeasureDistribution
  rw [Distribution.ofFun_apply hi]
  simp only [smul_eq_mul, mul_one]

theorem logPotential_locallyIntegrableOn_univ (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    LocallyIntegrableOn (measureLogPotential ν) (Set.univ : Set ℂ) (volume : Measure ℂ) := by
  apply (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mpr
  intro k _ hk
  obtain ⟨T, hT⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
  exact (logmoment_measureLogPotential_local_integrable ν hLog T).mono_set hT

theorem logPotential_distributional_laplacian (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) :
    planarDistributionLaplacian (planeFunctionDistribution (measureLogPotential ν)) =
      (2 * Real.pi) • planeMeasureDistribution ν := by
  ext φ
  rw [planarDistributionLaplacian_apply,
    planeFunctionDistribution_apply _ (logPotential_locallyIntegrableOn_univ ν hLog)]
  change (∫ z : ℂ, measureLogPotential ν z * planeTestLaplacian φ z) =
    (2 * Real.pi) * planeMeasureDistribution ν φ
  simp_rw [planeTestLaplacian_apply]
  rw [planeMeasureDistribution_apply]
  exact logPotential_classical_laplacian_pairing ν hLog φ φ.contDiff φ.hasCompactSupport

theorem planeFunctionDistribution_congr_ae (f g : ℂ → ℝ)
    (hfg : f =ᵐ[(volume : Measure ℂ)] g) : planeFunctionDistribution f = planeFunctionDistribution g := by
  apply Distribution.ofFun_congr_ae
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hfg

theorem logPotential_ae_distributional_laplacian (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν)
    (p : ℂ → ℝ) (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) :
    planarDistributionLaplacian (planeFunctionDistribution p) =
      (2 * Real.pi) • planeMeasureDistribution ν := by
  rw [planeFunctionDistribution_congr_ae p _ hp]
  exact logPotential_distributional_laplacian ν hLog

end EllipticLaw.Section4
