module
public import EllipticLaw.Section4.FockZeroHeightPotential
public import EllipticLaw.Section4.LogActivityConvexity
public import Mathlib.Analysis.Convex.Continuous

/-! # Continuity of the actual zero-height potential off the diagonal set -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem logActivityDysonPotential_continuous (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    Continuous (logActivityDysonPotential S hS) :=
  continuousOn_univ.mp ((logActivityDysonPotential_convex S hS).continuousOn isOpen_univ)

theorem dysonProfilePotential_logActivity_formula (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) :
    dysonProfilePotential S a hS z = if ∀ i, 0 < diagonalActivity a z i then
      logActivityDysonPotential S hS (fun i => Real.log (diagonalActivity a z i)) /
        (2 * Fintype.card ι) else 0 := by
  by_cases hz : ∀ i, 0 < diagonalActivity a z i
  · rw [dysonProfilePotential_off_centers S a hS z hz, if_pos hz]
    unfold logActivityDysonPotential
    have he : (fun i => Real.exp (Real.log (diagonalActivity a z i))) = diagonalActivity a z :=
      funext (fun i => Real.exp_log (hz i))
    simp only [he]
  · rw [dysonProfilePotential, dif_neg hz, if_neg hz]

theorem dysonProfilePotential_measurable (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    Measurable (dysonProfilePotential S a hS) := by
  have hset : MeasurableSet {z : ℂ | ∀ i, 0 < diagonalActivity a z i} :=
    by
    have h := MeasurableSet.iInter (fun i : ι => measurableSet_lt (measurable_const (a := (0 : ℝ)))
      ((measurable_pi_apply i).comp (diagonalActivity_continuous a).measurable))
    simpa only [Set.setOf_forall, Function.comp_apply] using h
  have hg : Measurable (fun z => logActivityDysonPotential S hS
      (fun i => Real.log (diagonalActivity a z i)) / (2 * Fintype.card ι)) := by
    apply Measurable.div_const
    exact (logActivityDysonPotential_continuous S hS).measurable.comp
      (measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp (diagonalActivity_continuous a).measurable).log))
  have he : dysonProfilePotential S a hS = (fun z => if ∀ i, 0 < diagonalActivity a z i then
      logActivityDysonPotential S hS (fun i => Real.log (diagonalActivity a z i)) / (2 * Fintype.card ι) else 0) :=
    funext (dysonProfilePotential_logActivity_formula S hS a)
  rw [he]
  exact hg.ite hset measurable_const

theorem dysonProfilePotential_continuousAt (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i) :
    ContinuousAt (dysonProfilePotential S a hS) z := by
  have hpos : ∀ᶠ w in nhds z, ∀ i, 0 < diagonalActivity a w i := by
    apply (eventually_all).mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp (diagonalActivity_continuous a).continuousAt).eventually (lt_mem_nhds (hz i))
  have hg : ContinuousAt (fun w => logActivityDysonPotential S hS
      (fun i => Real.log (diagonalActivity a w i)) / (2 * Fintype.card ι)) z := by
    apply ContinuousAt.div_const
    exact (logActivityDysonPotential_continuous S hS).continuousAt.comp
      (continuousAt_pi.mpr (fun i =>
        ((continuous_apply i).continuousAt.comp (diagonalActivity_continuous a).continuousAt).log (hz i).ne'))
  apply hg.congr_of_eventuallyEq
  filter_upwards [hpos] with w hw
  rw [dysonProfilePotential_logActivity_formula S hS a w, if_pos hw]

theorem fockZeroHeightLogPotentialRepresentative_measurable (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    Measurable (fockZeroHeightLogPotentialRepresentative S a) := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a]
  exact dysonProfilePotential_measurable S hS a

theorem fockZeroHeightLogPotentialRepresentative_continuousAt (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ) (hz : ∀ i, a i ≠ z) :
    ContinuousAt (fockZeroHeightLogPotentialRepresentative S a) z := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a]
  apply dysonProfilePotential_continuousAt S hS a z
  intro i
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i).symm))

end EllipticLaw.Section4
