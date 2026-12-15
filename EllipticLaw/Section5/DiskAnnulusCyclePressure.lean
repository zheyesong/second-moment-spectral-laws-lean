module

public import EllipticLaw.Section5.RealizingCyclePressureLimit
public import EllipticLaw.Section5.AnnularQuantileIdentification

/-! # Pressure convergence for the explicit two-weight disk-annulus construction -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem diskAnnulus_realizing_profile_eq {m : ℕ} [NeZero m] {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1) (L : ℕ) :
    realizingCycleProfile (m := m) (diskAnnulusProbabilityMeasure rMinus rPlus) L =
      weightedCycleProfile (finRotate (L + 1)) (Fin.last L)
        (diskAnnulusCycleWeights ((rMinus / rPlus) ^ 2) (rPlus ^ 2) L (cycleMidpoint (m := m))) := by
  obtain ⟨hα, hα1, hb, hb1, _⟩ := diskAnnulus_parameters hm hmp hp
  unfold realizingCycleProfile diskAnnulusProbabilityMeasure
  congr 1
  funext j
  exact annularGap_general_cycle_weights_eq hα hα1 hb hb1.le L cycleMidpoint
    (fun j => ⟨(cycleMidpoint_mem j).1, (cycleMidpoint_mem j).2.le⟩) j

theorem diskAnnulus_cycle_pressure_tendsto {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hmp : rMinus < rPlus) (hp : rPlus < 1)
    (m L : ℕ → ℕ) (hmInf : Tendsto m atTop atTop) (hLInf : Tendsto L atTop atTop) (t : ℝ) :
    Tendsto (fun n => scalarPermanentPressure
      (weightedCycleProfile (finRotate (L n + 1)) (Fin.last (L n))
        (diskAnnulusCycleWeights ((rMinus / rPlus) ^ 2) (rPlus ^ 2) (L n)
          (cycleMidpoint (m := m n)))) t) atTop
      (nhds (radialLogPressure (diskAnnulusProbabilityMeasure rMinus rPlus) t)) := by
  have hAdm := diskAnnulus_radial_admissibility hm hmp hp
  have h := realizing_cycle_pressure_tendsto (diskAnnulusProbabilityMeasure rMinus rPlus)
    hAdm.2.1 hAdm.2.2 m L hmInf hLInf t
  apply h.congr'
  filter_upwards [hmInf.eventually (eventually_gt_atTop 0)] with n hmn
  letI : NeZero (m n) := ⟨Nat.ne_of_gt hmn⟩
  rw [diskAnnulus_realizing_profile_eq hm hmp hp]

end EllipticLaw.Section5
