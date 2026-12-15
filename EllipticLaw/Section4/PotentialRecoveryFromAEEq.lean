module

public import EllipticLaw.Section4.DiskPotentialExcess

/-! # Measure recovery depends only on the planar almost-everywhere potential class -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem diskAverage_congr_planar_ae {f g : ℂ → ℝ}
    (hfg : f =ᵐ[(volume : Measure ℂ)] g) (R : ℝ) (z : ℂ) :
    diskAverage R f z = diskAverage R g z := by
  unfold diskAverage
  congr 1
  apply integral_congr_ae
  exact ae_restrict_of_ae ((measurePreserving_add_left (volume : Measure ℂ) z).quasiMeasurePreserving.ae hfg)

theorem potential_difference_measure_recovery (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν) {R : ℝ} (hR : 0 < R) :
    diskPotentialMeasure ν R = (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal
      ((4 / (Real.pi * R ^ 2)) * (diskAverage R p z - p z))) := by
  unfold diskPotentialMeasure
  apply withDensity_congr_ae
  filter_upwards [diskPotentialDensity_eq_potential_difference_ae ν hLog hR, hp] with z hz hpz
  rw [hz, diskAverage_congr_planar_ae hp R z, hpz]

theorem potential_class_recovery_test (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hLog : Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) ν) (p : ℂ → ℝ)
    (hp : p =ᵐ[(volume : Measure ℂ)] measureLogPotential ν)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hZero : Tendsto R atTop (nhds 0))
    {K : NNReal} (φ : ℂ → ℝ) (hφ : LipschitzWith K φ) {M : ℝ} (hM : ∀ z, |φ z| ≤ M) :
    Tendsto (fun n => (4 / (Real.pi * R n ^ 2)) * ∫ z : ℂ, φ z * (diskAverage (R n) p z - p z))
      atTop (nhds (∫ z, φ z ∂ν)) := by
  have he (n : ℕ) : (∫ z : ℂ, φ z * (diskAverage (R n) p z - p z)) =
      ∫ z : ℂ, φ z * (diskAverage (R n) (measureLogPotential ν) z - measureLogPotential ν z) := by
    apply integral_congr_ae
    filter_upwards [hp] with z hz
    rw [diskAverage_congr_planar_ae hp, hz]
  simp_rw [he]
  exact logmoment_potential_recovery_test ν hLog R hR hZero φ hφ hM

end EllipticLaw.Section4
