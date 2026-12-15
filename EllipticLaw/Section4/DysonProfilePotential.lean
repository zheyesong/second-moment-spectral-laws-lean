module

public import EllipticLaw.Section4.ZeroHeightDysonPotential
public import EllipticLaw.Section4.DysonPotentialContinuity
public import EllipticLaw.Section4.PlanarActivityAverage

/-! # The measurable planar potential of the constructed zero-height finite solution

At the finitely many diagonal centers the real-valued extension is set to zero.
No Brown-measure identification is included in this definition.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dysonProfilePotential (S : Profile ι) (a : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) : ℝ :=
  if h : ∀ i, 0 < diagonalActivity a z i then
    zeroHeightDysonPotential S (diagonalActivity a z) hS h / (2 * Fintype.card ι) else 0

theorem dysonProfilePotential_off_centers (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) (hz : ∀ i, 0 < diagonalActivity a z i) :
    dysonProfilePotential S a hS z =
      zeroHeightDysonPotential S (diagonalActivity a z) hS hz / (2 * Fintype.card ι) := by
  rw [dysonProfilePotential, dif_pos hz]

theorem diagonalActivity_continuous (a : ι → ℂ) : Continuous (diagonalActivity a) := by
  apply continuous_pi_iff.mpr
  intro i
  unfold diagonalActivity
  fun_prop

theorem regularizedDysonProfilePotential_continuous (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {η : ℝ} (hη : 0 < η) :
    Continuous (fun z => finiteDysonPotential S (diagonalActivity a z) hS
      (fun i => sq_nonneg _) hη / (2 * Fintype.card ι)) :=
  (finiteDysonPotential_continuous_path (fun _ : ℂ => S) (diagonalActivity a) (fun _ => η)
    continuous_const (diagonalActivity_continuous a) continuous_const (fun _ => hS)
    (fun _ i => sq_nonneg _) (fun _ => hη)).div_const _

theorem dysonProfilePotential_aemeasurable (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) : AEMeasurable (dysonProfilePotential S a hS) (volume : Measure ℂ) := by
  let f : ℕ → ℂ → ℝ := fun n z => finiteDysonPotential S (diagonalActivity a z) hS
    (fun i => sq_nonneg _) (Real.exp_pos (-(n : ℝ))) / (2 * Fintype.card ι)
  have hf (n : ℕ) : Measurable (f n) := (regularizedDysonProfilePotential_continuous S a hS (Real.exp_pos (-(n : ℝ)))).measurable
  apply aemeasurable_of_tendsto_metrizable_ae' (fun n => (hf n).aemeasurable)
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  have hh := (logHeightDysonPotential_tendsto S (diagonalActivity a z) hS hz).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => finiteDysonPotential S (diagonalActivity a z) hS (fun i => (hz i).le)
    (Real.exp_pos (-(n : ℝ)))) atTop (nhds (zeroHeightDysonPotential S (diagonalActivity a z) hS hz)) at hh
  have hs := hh.div_const (2 * Fintype.card ι : ℝ)
  rw [dysonProfilePotential_off_centers S a hS z hz]
  exact hs

theorem permanentPressure_measurable (S : Profile ι) (a : ι → ℂ) : Measurable (permanentPressure S a) := by
  unfold permanentPressure activityMatrix Matrix.permanent diagonalActivity
  fun_prop

end EllipticLaw.Section4
