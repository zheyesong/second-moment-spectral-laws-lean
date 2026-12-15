module

public import EllipticLaw.Section5.StochasticDysonPotential
public import EllipticLaw.Section4.FockBrownPointwisePotential

/-! # Every doubly stochastic finite profile has the circular Brown law -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem stochastic_fockBrownMeasure_eq_circular (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, ∑ j, S i j = 1)
    (hCols : ∀ j, ∑ i, S i j = 1) :
    fockBrownMeasure S hS (fun _ => 0) = circularProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  apply compact_measure_eq_of_ae_potential_eq _ _
    (fockBrownMeasure_ae_norm_le S hS (fun _ => 0)) circularProbabilityMeasure_ae_norm_le
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  have hq : ∀ i : ι, 0 < diagonalActivity (fun _ => 0) z i := by
    intro i
    simpa only [diagonalActivity, sub_zero] using sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [fockBrownMeasure_potential_eq_dyson S hS (fun _ => 0) z hq]
  have he : diagonalActivity (fun _ : ι => 0) z = fun _ => ‖z‖ ^ 2 := by
    funext i
    simp only [diagonalActivity, sub_zero]
  simp only [he]
  rw [zeroHeightDysonPotential_stochastic S hS hRows hCols (sq_pos_of_pos (norm_pos_iff.mpr hz)),
    circularProbabilityMeasure_potential, diskLogPotential_formula zero_lt_one]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : ‖z‖ ^ 2 ≤ 1 ↔ ‖z‖ ≤ 1 := by constructor <;> intro hh <;> nlinarith [norm_nonneg z]
  simp only [hi, Real.log_one, one_pow, mul_one, add_zero, zero_add]
  split_ifs
  · field_simp
    <;> ring
  · rw [Real.log_pow]
    field_simp
    <;> ring

end EllipticLaw.Section5
