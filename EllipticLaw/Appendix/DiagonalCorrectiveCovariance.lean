module

public import EllipticLaw.Appendix.DiagonalSmoothedCovariance

/-! # Appendix A.5: the corrective covariance and law for the diagonal -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.correctionWeight (D : DiagonalLaw) (ell : ℝ) (m : ℕ) : ℝ≥0 :=
  Real.toNNReal (4 * covarianceOperatorError (coordinateCovariance (D.smoothedTruncationLaw m)) (coordinateCovariance D.law) / ell)

theorem DiagonalLaw.correctionWeight_coe (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell) (m : ℕ) :
    (D.correctionWeight ell m : ℝ) =
      4 * covarianceOperatorError (coordinateCovariance (D.smoothedTruncationLaw m)) (coordinateCovariance D.law) / ell := by
  unfold DiagonalLaw.correctionWeight
  have hnonneg : 0 ≤ 4 * covarianceOperatorError (coordinateCovariance (D.smoothedTruncationLaw m))
      (coordinateCovariance D.law) / ell :=
    div_nonneg (mul_nonneg (by norm_num) (covarianceOperatorError_nonneg _ _)) hell.le
  exact Real.coe_toNNReal _ hnonneg

theorem DiagonalLaw.correctionWeight_tendsto_zero (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell) :
    Tendsto (fun m => (D.correctionWeight ell m : ℝ)) atTop (nhds 0) := by
  have h := (D.smoothedTruncation_covariance_operator_error_tendsto.const_mul 4).div_const ell
  simpa only [D.correctionWeight_coe hell, mul_zero, zero_div] using h

def DiagonalLaw.correctiveCovariance (D : DiagonalLaw) (ell : ℝ) (m : ℕ) : Matrix (Fin D.dim) (Fin D.dim) ℝ :=
  repairCovariance (coordinateCovariance D.law) (coordinateCovariance (D.smoothedTruncationLaw m)) (D.correctionWeight ell m)

theorem DiagonalLaw.exists_correction_gap (D : DiagonalLaw) :
    ∃ ell : ℝ, 0 < ell ∧ ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law := by
  let : NeZero D.dim := ⟨D.dim_pos.ne'⟩
  exact covariance_posDef_gap _ D.coordinateCovariance_posDef

theorem DiagonalLaw.correctiveCovariance_eventual_bounds (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop,
      (ell / 2) • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ D.correctiveCovariance ell m ∧
      (D.correctiveCovariance ell m).PosDef ∧
      ‖D.correctiveCovariance ell m‖ ≤ ‖coordinateCovariance D.law‖ + ell / 2 ∧
      (D.correctionWeight ell m : ℝ) < 1 := by
  let : NeZero D.dim := ⟨D.dim_pos.ne'⟩
  filter_upwards [(tendsto_order.mp D.smoothedTruncation_covariance_operator_error_tendsto).2
    (ell / 4) (by positivity)] with m hm
  let Γ := coordinateCovariance D.law
  let Γm := coordinateCovariance (D.smoothedTruncationLaw m)
  let h := covarianceOperatorError Γm Γ
  have hn : ‖Γm - Γ‖ = h := rfl
  have hsym : Γm.IsHermitian := coordinateCovariance_symmetric _
  have hΓsym : Γ.IsHermitian := coordinateCovariance_symmetric _
  have hsmall : h < ell / 4 := hm
  have hw := D.correctionWeight_coe hell m
  by_cases hz : h = 0
  · have heq : Γm = Γ := (covarianceOperatorError_eq_zero_iff Γm Γ).mp hz
    have hzero : (D.correctionWeight ell m : ℝ) = 0 := by
      rw [hw]
      change 4 * h / ell = 0
      rw [hz, mul_zero, zero_div]
    have he : D.correctiveCovariance ell m = Γ := by
      rw [DiagonalLaw.correctiveCovariance, hzero]
      change repairCovariance Γ Γm 0 = Γ
      simp only [repairCovariance, heq, sub_self, smul_zero, add_zero]
    rw [he, hzero]
    refine ⟨?_, D.coordinateCovariance_posDef, by linarith, by norm_num⟩
    exact (smul_le_smul_of_nonneg_right (by linarith : ell / 2 ≤ ell) (Matrix.PosSemidef.one (n := Fin D.dim) (R := ℝ)).nonneg).trans hgap
  · have hh : 0 < h := lt_of_le_of_ne (covarianceOperatorError_nonneg _ _) (Ne.symm hz)
    have he : D.correctiveCovariance ell m = repairCovariance Γ Γm (4 * h / ell) := by
      rw [DiagonalLaw.correctiveCovariance, hw]
    rw [he, hw]
    exact ⟨repaired_covariance_uniform_lower Γ Γm hΓsym hsym hell hh hsmall.le hn hgap,
      repaired_covariance_posDef Γ Γm hΓsym hsym hell hh hsmall.le hn hgap,
      repaired_covariance_uniform_norm Γ Γm hell hh hsmall.le hn,
      covariance_repair_weight_lt_one hell hsmall⟩

def DiagonalLaw.correctiveLaw (D : DiagonalLaw) (ell : ℝ) (m : ℕ) : Measure (Coordinates D.dim) :=
  covarianceCubeLaw (D.correctiveCovariance ell m)

instance DiagonalLaw.correctiveLaw_probability (D : DiagonalLaw) (ell : ℝ) (m : ℕ) :
    IsProbabilityMeasure (D.correctiveLaw ell m) := covarianceCubeLaw_probability _

theorem DiagonalLaw.correctiveLaw_centered (D : DiagonalLaw) (ell : ℝ) (m : ℕ) :
    (∫ x : Coordinates D.dim, x ∂D.correctiveLaw ell m) = 0 := covarianceCubeLaw_centered _

theorem DiagonalLaw.correctiveLaw_covariance_eventually (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, coordinateCovariance (D.correctiveLaw ell m) = D.correctiveCovariance ell m :=
  (D.correctiveCovariance_eventual_bounds hell hgap).mono
    (fun _ hm => covarianceCubeLaw_covariance _ hm.2.1.posSemidef)

theorem DiagonalLaw.correctiveLaw_uniform_density_bound (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, D.correctiveLaw ell m ≤ (C : ℝ≥0∞) • volume := by
  refine ⟨Real.toNNReal ((Real.sqrt ((ell / 2) ^ D.dim))⁻¹), ?_⟩
  filter_upwards [D.correctiveCovariance_eventual_bounds hell hgap] with m hm
  exact covarianceCubeLaw_uniform_density _ hm.2.1 (by positivity) hm.1

theorem DiagonalLaw.correctiveLaw_uniform_support (D : DiagonalLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin D.dim) (Fin D.dim) ℝ) ≤ coordinateCovariance D.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂D.correctiveLaw ell m,
      ‖x‖ ≤ Real.sqrt (‖coordinateCovariance D.law‖ + ell / 2) * (((D.dim : ℝ) + 1) * Real.sqrt 3) :=
  (D.correctiveCovariance_eventual_bounds hell hgap).mono
    (fun _ hm => covarianceCubeLaw_uniform_support _ hm.2.1.posSemidef hm.2.2.1)

end EllipticLaw
