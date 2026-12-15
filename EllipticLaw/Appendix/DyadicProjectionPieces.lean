module

public import EllipticLaw.Appendix.CoordinateHighFrequencyGap
public import EllipticLaw.Appendix.CharacteristicSquareWindow
public import EllipticLaw.Appendix.WeightedFourthSum

/-! # Dyadic pieces of bounded-density coordinate projections -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def dyadicCoordinatePiece (d : ℕ) : ℕ → Set (Fin d → ℝ)
  | 0 => realCoordinateCube d 1
  | j + 1 => realCoordinateCube d ((2 : ℝ) ^ (j + 1)) \ realCoordinateCube d ((2 : ℝ) ^ j)

theorem dyadicCoordinatePiece_measurable (d j : ℕ) : MeasurableSet (dyadicCoordinatePiece d j) := by
  cases j with
  | zero => exact realCoordinateCube_measurable _ _
  | succ j => exact (realCoordinateCube_measurable _ _).diff (realCoordinateCube_measurable _ _)

theorem dyadicCoordinatePiece_subset_cube (d j : ℕ) :
    dyadicCoordinatePiece d j ⊆ realCoordinateCube d ((2 : ℝ) ^ j) := by
  cases j with
  | zero => simp only [dyadicCoordinatePiece, pow_zero, Set.Subset.rfl]
  | succ j => exact Set.diff_subset

def dyadicProjectionPiece {d : ℕ} (μ : Measure (Fin d → ℝ)) (l : Fin d → ℝ) (j : ℕ) : Measure ℝ :=
  (μ.restrict (dyadicCoordinatePiece d j)).map (realCoordinateForm l)

instance dyadicProjectionPiece_finite {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (l : Fin d → ℝ) (j : ℕ) : IsFiniteMeasure (dyadicProjectionPiece μ l j) := by
  unfold dyadicProjectionPiece
  infer_instance

theorem dyadicProjectionPiece_mass {d : ℕ} (μ : Measure (Fin d → ℝ)) (l : Fin d → ℝ) (j : ℕ) :
    (dyadicProjectionPiece μ l j).real Set.univ = μ.real (dyadicCoordinatePiece d j) := by
  unfold dyadicProjectionPiece
  rw [map_measureReal_apply (by unfold realCoordinateForm; fun_prop) MeasurableSet.univ]
  simp

theorem dyadicProjectionPiece_mass_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (l : Fin d → ℝ) (j : ℕ) : (dyadicProjectionPiece μ l j).real Set.univ ≤ 1 := by
  rw [dyadicProjectionPiece_mass]
  simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ (dyadicCoordinatePiece d j))

theorem dyadicProjectionPiece_tail_mass {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hi : Integrable realCoordinateSquareSum μ) {M : ℝ}
    (hm : (∫ x, realCoordinateSquareSum x ∂μ) ≤ M) (l : Fin d → ℝ) (j : ℕ) :
    (dyadicProjectionPiece μ l (j + 1)).real Set.univ ≤ M / ((2 : ℝ) ^ j) ^ 2 := by
  rw [dyadicProjectionPiece_mass]
  have hs : dyadicCoordinatePiece d (j + 1) ⊆ (realCoordinateCube d ((2 : ℝ) ^ j))ᶜ :=
    Set.diff_subset_compl _ _
  exact (measureReal_mono hs).trans ((coordinateCube_complement_secondMoment_bound μ hi (by positivity)).trans
    (div_le_div_of_nonneg_right hm (by positivity)))

def dyadicProjectionDensity (D : ℝ≥0) (j : ℕ) : ℝ≥0 := 16 * D * ((2 : ℝ≥0) ^ j) ^ 3

theorem dyadicProjectionDensity_coe (D : ℝ≥0) (j : ℕ) :
    (dyadicProjectionDensity D j : ℝ) = 16 * (D : ℝ) * ((2 : ℝ) ^ j) ^ 3 := by
  simp [dyadicProjectionDensity]

theorem dyadicProjectionPiece_density {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Fin (n + 1) → ℝ)) {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (l : Fin (n + 1) → ℝ) (hl : realRowEnergy l = 1) (j : ℕ) :
    dyadicProjectionPiece μ l j ≤ (dyadicProjectionDensity D j : ℝ≥0∞) • volume := by
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  have hp := Measure.map_mono
    (Measure.restrict_mono_set μ (dyadicCoordinatePiece_subset_cube (n + 1) j)) hf
  have hc := coordinate_projection_truncated_density hn μ hD l hl
    (show 1 ≤ (2 : ℝ) ^ j by exact one_le_pow₀ (by norm_num))
  have hb : (dyadicProjectionDensity D j : ℝ≥0∞) =
      ENNReal.ofReal (16 * (D : ℝ) * ((2 : ℝ) ^ j) ^ 3) := by
    rw [← ENNReal.ofReal_coe_nnreal, dyadicProjectionDensity_coe]
  rw [hb]
  exact hp.trans (hc.trans (smul_le_smul_left _ Measure.restrict_le_self))

theorem charFun_add_finite_measures (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp only [charFun_apply_real]
  apply integral_add_measure
  · simpa only [Complex.ofReal_mul] using integrable_real_exp_char μ t
  · simpa only [Complex.ofReal_mul] using integrable_real_exp_char ν t

theorem dyadic_cube_charFun_eq_sum {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (l : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    charFun ((μ.restrict (realCoordinateCube d ((2 : ℝ) ^ N))).map (realCoordinateForm l)) t =
      ∑ j ∈ Finset.range (N + 1), charFun (dyadicProjectionPiece μ l j) t := by
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  induction N with
  | zero => simp [dyadicProjectionPiece, dyadicCoordinatePiece]
  | succ N ih =>
    have hsub : realCoordinateCube d ((2 : ℝ) ^ N) ⊆ realCoordinateCube d ((2 : ℝ) ^ (N + 1)) := by
      intro x hx i
      exact (hx i).trans (by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ 2 ^ N by positivity])
    have he := Measure.restrict_inter_add_sdiff (μ := μ)
      (realCoordinateCube d ((2 : ℝ) ^ (N + 1))) (realCoordinateCube_measurable d ((2 : ℝ) ^ N))
    rw [Set.inter_eq_right.mpr hsub] at he
    rw [← he, Measure.map_add _ _ hf, charFun_add_finite_measures, ih]
    rw [Finset.sum_range_succ (n := N + 1)]
    rfl

end EllipticLaw
