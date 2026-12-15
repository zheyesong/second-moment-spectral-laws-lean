module

public import EllipticLaw.Appendix.CovarianceOperatorError
public import EllipticLaw.Appendix.CovarianceRepairBounds
public import EllipticLaw.Appendix.CovarianceCubeBounds

/-! # Appendix A.5: actual corrective weights and covariance laws for the smoothed pair -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.correctionWeight (P : PairLaw) (ell : ℝ) (m : ℕ) : ℝ≥0 :=
  Real.toNNReal (4 * covarianceOperatorError (coordinateCovariance (P.smoothedTruncationLaw m)) (coordinateCovariance P.law) / ell)

theorem PairLaw.correctionWeight_coe (P : PairLaw) {ell : ℝ} (hell : 0 < ell) (m : ℕ) :
    (P.correctionWeight ell m : ℝ) =
      4 * covarianceOperatorError (coordinateCovariance (P.smoothedTruncationLaw m)) (coordinateCovariance P.law) / ell := by
  unfold PairLaw.correctionWeight
  have hnonneg : 0 ≤ 4 * covarianceOperatorError (coordinateCovariance (P.smoothedTruncationLaw m))
      (coordinateCovariance P.law) / ell :=
    div_nonneg (mul_nonneg (by norm_num) (covarianceOperatorError_nonneg _ _)) hell.le
  exact Real.coe_toNNReal _ hnonneg

theorem PairLaw.correctionWeight_tendsto_zero (P : PairLaw) {ell : ℝ} (hell : 0 < ell) :
    Tendsto (fun m => (P.correctionWeight ell m : ℝ)) atTop (nhds 0) := by
  have h := (P.smoothedTruncation_covariance_operator_error_tendsto.const_mul 4).div_const ell
  simpa only [P.correctionWeight_coe hell, mul_zero, zero_div] using h

def PairLaw.correctiveCovariance (P : PairLaw) (ell : ℝ) (m : ℕ) : Matrix (Fin P.dim) (Fin P.dim) ℝ :=
  repairCovariance (coordinateCovariance P.law) (coordinateCovariance (P.smoothedTruncationLaw m)) (P.correctionWeight ell m)

theorem PairLaw.exists_correction_gap (P : PairLaw) :
    ∃ ell : ℝ, 0 < ell ∧ ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law := by
  let : NeZero P.dim := ⟨P.dim_pos.ne'⟩
  exact covariance_posDef_gap _ P.coordinateCovariance_posDef

set_option maxHeartbeats 1000000 in
theorem PairLaw.correctiveCovariance_eventual_bounds (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop,
      (ell / 2) • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ P.correctiveCovariance ell m ∧
      (P.correctiveCovariance ell m).PosDef ∧
      ‖P.correctiveCovariance ell m‖ ≤ ‖coordinateCovariance P.law‖ + ell / 2 ∧
      (P.correctionWeight ell m : ℝ) < 1 := by
  let : NeZero P.dim := ⟨P.dim_pos.ne'⟩
  filter_upwards [(tendsto_order.mp P.smoothedTruncation_covariance_operator_error_tendsto).2
    (ell / 4) (by positivity)] with m hm
  let Γ := coordinateCovariance P.law
  let Γm := coordinateCovariance (P.smoothedTruncationLaw m)
  let h := covarianceOperatorError Γm Γ
  have hn : ‖Γm - Γ‖ = h := rfl
  have hsym : Γm.IsHermitian := coordinateCovariance_symmetric _
  have hΓsym : Γ.IsHermitian := coordinateCovariance_symmetric _
  have hsmall : h < ell / 4 := hm
  have hw := P.correctionWeight_coe hell m
  by_cases hz : h = 0
  · have heq : Γm = Γ := (covarianceOperatorError_eq_zero_iff Γm Γ).mp hz
    have hzero : (P.correctionWeight ell m : ℝ) = 0 := by
      rw [hw]
      change 4 * h / ell = 0
      rw [hz, mul_zero, zero_div]
    have he : P.correctiveCovariance ell m = Γ := by
      rw [PairLaw.correctiveCovariance, hzero]
      change repairCovariance Γ Γm 0 = Γ
      simp only [repairCovariance, heq, sub_self, smul_zero, add_zero]
    rw [he, hzero]
    refine ⟨?_, P.coordinateCovariance_posDef, by linarith, by norm_num⟩
    exact (smul_le_smul_of_nonneg_right (by linarith : ell / 2 ≤ ell) (Matrix.PosSemidef.one (n := Fin P.dim) (R := ℝ)).nonneg).trans hgap
  · have hh : 0 < h := lt_of_le_of_ne (covarianceOperatorError_nonneg _ _) (Ne.symm hz)
    have he : P.correctiveCovariance ell m = repairCovariance Γ Γm (4 * h / ell) := by
      rw [PairLaw.correctiveCovariance, hw]
    rw [he, hw]
    exact ⟨repaired_covariance_uniform_lower Γ Γm hΓsym hsym hell hh hsmall.le hn hgap,
      repaired_covariance_posDef Γ Γm hΓsym hsym hell hh hsmall.le hn hgap,
      repaired_covariance_uniform_norm Γ Γm hell hh hsmall.le hn,
      covariance_repair_weight_lt_one hell hsmall⟩

def PairLaw.correctiveLaw (P : PairLaw) (ell : ℝ) (m : ℕ) : Measure (Coordinates P.dim) :=
  covarianceCubeLaw (P.correctiveCovariance ell m)

instance PairLaw.correctiveLaw_probability (P : PairLaw) (ell : ℝ) (m : ℕ) :
    IsProbabilityMeasure (P.correctiveLaw ell m) := covarianceCubeLaw_probability _

theorem PairLaw.correctiveLaw_centered (P : PairLaw) (ell : ℝ) (m : ℕ) :
    (∫ x : Coordinates P.dim, x ∂P.correctiveLaw ell m) = 0 := covarianceCubeLaw_centered _

theorem PairLaw.correctiveLaw_covariance_eventually (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, coordinateCovariance (P.correctiveLaw ell m) = P.correctiveCovariance ell m :=
  (P.correctiveCovariance_eventual_bounds hell hgap).mono
    (fun _ hm => covarianceCubeLaw_covariance _ hm.2.1.posSemidef)

theorem PairLaw.correctiveLaw_uniform_density_bound (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, P.correctiveLaw ell m ≤ (C : ℝ≥0∞) • volume := by
  refine ⟨Real.toNNReal ((Real.sqrt ((ell / 2) ^ P.dim))⁻¹), ?_⟩
  filter_upwards [P.correctiveCovariance_eventual_bounds hell hgap] with m hm
  exact covarianceCubeLaw_uniform_density _ hm.2.1 (by positivity) hm.1

theorem PairLaw.correctiveLaw_uniform_support (P : PairLaw) {ell : ℝ} (hell : 0 < ell)
    (hgap : ell • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ) ≤ coordinateCovariance P.law) :
    ∀ᶠ m in atTop, ∀ᵐ x ∂P.correctiveLaw ell m,
      ‖x‖ ≤ Real.sqrt (‖coordinateCovariance P.law‖ + ell / 2) * (((P.dim : ℝ) + 1) * Real.sqrt 3) :=
  (P.correctiveCovariance_eventual_bounds hell hgap).mono
    (fun _ hm => covarianceCubeLaw_uniform_support _ hm.2.1.posSemidef hm.2.2.1)

end EllipticLaw
