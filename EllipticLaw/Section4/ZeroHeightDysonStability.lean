module

public import EllipticLaw.Section4.ZeroHeightDysonPotential
public import EllipticLaw.Section4.DysonVarianceRescaling

/-! # Stability of the constructed finite zero-height potential -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zeroHeightDysonPotential_activity_ratio_bounds (S : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hqq : ∀ i, q i ≤ q' i) :
    0 ≤ zeroHeightDysonPotential S q' hS (fun i => (hq i).trans_le (hqq i)) - zeroHeightDysonPotential S q hS hq ∧
      zeroHeightDysonPotential S q' hS (fun i => (hq i).trans_le (hqq i)) - zeroHeightDysonPotential S q hS hq ≤
        ∑ i, Real.log (q' i / q i) := by
  have hlim : Tendsto (fun t : ℝ => logHeightDysonPotential S q' hS (fun i => (hq i).le.trans (hqq i)) t -
      logHeightDysonPotential S q hS (fun i => (hq i).le) t) atTop
      (nhds (zeroHeightDysonPotential S q' hS (fun i => (hq i).trans_le (hqq i)) - zeroHeightDysonPotential S q hS hq)) :=
    (logHeightDysonPotential_tendsto S q' hS (fun i => (hq i).trans_le (hqq i))).sub
      (logHeightDysonPotential_tendsto S q hS hq)
  exact ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall (fun t =>
    (finiteDysonPotential_activity_ratio_bounds S q q' hS hq hqq (Real.exp_pos (-t))).1)),
    le_of_tendsto hlim (Filter.Eventually.of_forall (fun t =>
      (finiteDysonPotential_activity_ratio_bounds S q q' hS hq hqq (Real.exp_pos (-t))).2))⟩

theorem zeroHeightDysonPotential_profile_mono (S T : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hST : ∀ i j, S i j ≤ T i j) (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential S q hS hq ≤
      zeroHeightDysonPotential T q (fun i j => (hS i j).trans (hST i j)) hq := by
  apply le_of_tendsto_of_tendsto (logHeightDysonPotential_tendsto S q hS hq)
    (logHeightDysonPotential_tendsto T q (fun i j => (hS i j).trans (hST i j)) hq)
  exact Filter.Eventually.of_forall (fun t => finiteDysonPotential_profile_mono S T q hS hST
    (fun i => (hq i).le) (Real.exp_pos (-t)))

theorem zeroHeightDysonPotential_rescaling_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ zeroHeightDysonPotential S q hS hq -
      zeroHeightDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq ∧
    zeroHeightDysonPotential S q hS hq -
      zeroHeightDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq ≤ rescalingTotal r c := by
  have hlim : Tendsto (fun t : ℝ => logHeightDysonPotential S q hS (fun i => (hq i).le) t -
      logHeightDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) (fun i => (hq i).le) t) atTop
      (nhds (zeroHeightDysonPotential S q hS hq -
        zeroHeightDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq)) :=
    (logHeightDysonPotential_tendsto S q hS hq).sub
      (logHeightDysonPotential_tendsto (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq)
  exact ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall (fun t =>
    (finiteDysonPotential_rescaling_bounds S q hS (fun i => (hq i).le) r c hr hc (Real.exp_pos (-t))).1)),
    le_of_tendsto hlim (Filter.Eventually.of_forall (fun t =>
      (finiteDysonPotential_rescaling_bounds S q hS (fun i => (hq i).le) r c hr hc (Real.exp_pos (-t))).2))⟩

end EllipticLaw.Section4
