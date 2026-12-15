module

public import EllipticLaw.Appendix.ConditionalDensity
public import EllipticLaw.Appendix.CoordinateMoments

/-! # Appendix A.5: actual pair and diagonal truncations -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

def PairLaw.truncationSet (P : PairLaw) (m : ℕ) : Set (Coordinates P.dim) :=
  {x | ‖P.U x‖ ≤ (m : ℝ) ∧ ‖P.V x‖ ≤ (m : ℝ)}

theorem PairLaw.truncationSet_measurable (P : PairLaw) (m : ℕ) : MeasurableSet (P.truncationSet m) :=
  (measurableSet_le P.U.continuous_of_finiteDimensional.norm.measurable measurable_const).inter
    (measurableSet_le P.V.continuous_of_finiteDimensional.norm.measurable measurable_const)

theorem PairLaw.truncationSet_monotone (P : PairLaw) : Monotone P.truncationSet := by
  intro m n hmn x hx
  have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨hx.1.trans h, hx.2.trans h⟩

theorem PairLaw.truncationSet_cover (P : PairLaw) : (⋃ m, P.truncationSet m) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt (max ‖P.U x‖ ‖P.V x‖)
  exact Set.mem_iUnion.mpr ⟨m, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le⟩

theorem PairLaw.truncation_probability_tendsto (P : PairLaw) :
    Tendsto (fun m => P.law.real (P.truncationSet m)) atTop (nhds 1) :=
  exhaustion_probability_tendsto_one P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover

theorem PairLaw.redraw_U_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 - P.U (redrawState (P.truncationSet m) ω)‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet m)) atTop (nhds 0) :=
  redraw_mean_square_tendsto_zero P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_U

theorem PairLaw.redraw_V_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.V ω.1 - P.V (redrawState (P.truncationSet m) ω)‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet m)) atTop (nhds 0) :=
  redraw_mean_square_tendsto_zero P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_V

theorem PairLaw.redraw_UV_error_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 -
        P.U (redrawState (P.truncationSet m) ω) * P.V (redrawState (P.truncationSet m) ω)‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet m)) atTop (nhds 0) :=
  redraw_mean_square_tendsto_zero P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover (f := fun x => P.U x * P.V x) P.memLp_UV

theorem PairLaw.truncated_marginals_bounded (P : PairLaw) (m : ℕ) :
    ∀ᵐ x ∂cond P.law (P.truncationSet m), ‖P.U x‖ ≤ (m : ℝ) ∧ ‖P.V x‖ ≤ (m : ℝ) :=
  ae_cond_mem (P.truncationSet_measurable m)

theorem PairLaw.truncated_uniform_density_bound (P : PairLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      cond P.law (P.truncationSet m) ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := P.bounded_density
  refine ⟨2 * C, ?_⟩
  filter_upwards [((tendsto_order.mp P.truncation_probability_tendsto).1 (1 / 2) (by norm_num))] with m hm
  exact boundedDensity_cond_twice P.law (P.truncationSet m) (P.truncationSet_measurable m) hm.le C hC

def DiagonalLaw.truncationSet (D : DiagonalLaw) (m : ℕ) : Set (Coordinates D.dim) :=
  {x | ‖D.label x‖ ≤ (m : ℝ)}

theorem DiagonalLaw.truncationSet_measurable (D : DiagonalLaw) (m : ℕ) : MeasurableSet (D.truncationSet m) :=
  measurableSet_le D.label.continuous_of_finiteDimensional.norm.measurable measurable_const

theorem DiagonalLaw.truncationSet_monotone (D : DiagonalLaw) : Monotone D.truncationSet := by
  intro m n hmn x hx
  change ‖D.label x‖ ≤ (m : ℝ) at hx
  change ‖D.label x‖ ≤ (n : ℝ)
  exact hx.trans (by exact_mod_cast hmn)

theorem DiagonalLaw.truncationSet_cover (D : DiagonalLaw) : (⋃ m, D.truncationSet m) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt ‖D.label x‖
  exact Set.mem_iUnion.mpr ⟨m, hm.le⟩

theorem DiagonalLaw.redraw_label_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ ω : Coordinates D.dim × Coordinates D.dim,
      ‖D.label ω.1 - D.label (redrawState (D.truncationSet m) ω)‖ ^ 2
      ∂redrawCoupling D.law (D.truncationSet m)) atTop (nhds 0) :=
  redraw_mean_square_tendsto_zero D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover D.memLp_label

theorem DiagonalLaw.truncation_probability_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => D.law.real (D.truncationSet m)) atTop (nhds 1) :=
  exhaustion_probability_tendsto_one D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover

theorem DiagonalLaw.truncated_uniform_density_bound (D : DiagonalLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      cond D.law (D.truncationSet m) ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := D.bounded_density
  refine ⟨2 * C, ?_⟩
  filter_upwards [((tendsto_order.mp D.truncation_probability_tendsto).1 (1 / 2) (by norm_num))] with m hm
  exact boundedDensity_cond_twice D.law (D.truncationSet m) (D.truncationSet_measurable m) hm.le C hC

end EllipticLaw
