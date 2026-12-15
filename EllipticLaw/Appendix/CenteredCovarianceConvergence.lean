module

public import EllipticLaw.Appendix.CenteredLaws
public import EllipticLaw.Appendix.CenteredRedraw

/-! # Appendix A.5: the centered truncated covariance approaches the prescribed one -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

def PairLaw.centeredTruncationLaw (P : PairLaw) (m : ℕ) : Measure (Coordinates P.dim) :=
  centeredCoordinateLaw (cond P.law (P.truncationSet m))

theorem PairLaw.centeredTruncation_covariance_entry_tendsto (P : PairLaw) (i j : Fin P.dim) :
    Tendsto (fun m => coordinateCovariance (P.centeredTruncationLaw m) i j) atTop
      (nhds (coordinateCovariance P.law i j)) := by
  have h := (P.truncated_coordinateProduct_tendsto i j).sub
    ((P.truncated_coordinate_mean_tendsto i).mul (P.truncated_coordinate_mean_tendsto j))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  have := cond_isProbabilityMeasure (μ := P.law) hm
  have hμ := memLp_cond_of_memLp P.law (P.truncationSet m) hm P.memLp_coordinates
  have he := centeredCoordinateLaw_covariance (cond P.law (P.truncationSet m)) hμ i j
  rw [coordinateMean_apply _ hμ i, coordinateMean_apply _ hμ j] at he
  exact he.symm

theorem PairLaw.centeredTruncation_covariance_tendsto (P : PairLaw) :
    Tendsto (fun m => coordinateCovariance (P.centeredTruncationLaw m)) atTop
      (nhds (coordinateCovariance P.law)) :=
  tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => P.centeredTruncation_covariance_entry_tendsto i j))

def matrixEntryError {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, |A i j - B i j|

theorem matrixEntryError_nonneg {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matrixEntryError A B := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem PairLaw.centeredTruncation_covariance_error_tendsto (P : PairLaw) :
    Tendsto (fun m => matrixEntryError (coordinateCovariance (P.centeredTruncationLaw m))
      (coordinateCovariance P.law)) atTop (nhds 0) := by
  have hc : Continuous (fun A : Matrix (Fin P.dim) (Fin P.dim) ℝ =>
      matrixEntryError A (coordinateCovariance P.law)) := by
    unfold matrixEntryError
    fun_prop
  have h := hc.continuousAt.tendsto.comp P.centeredTruncation_covariance_tendsto
  simpa only [Function.comp_def, matrixEntryError, sub_self, abs_zero, Finset.sum_const_zero] using h

end EllipticLaw
