module

public import EllipticLaw.Appendix.BoundedPairApproximation
public import EllipticLaw.Appendix.BoundedDiagonalApproximation

/-! # Exact coordinate second moments of the bounded approximation family -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinate_secondMoment_eq_trace {d : ℕ} (μ : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    (∫ x : Coordinates d, ‖x‖^2 ∂μ) = ∑ i, coordinateCovariance μ i i := by
  have he : (fun x : Coordinates d => ‖x‖^2) = (fun x => ∑ i, (x i)^2) := by
    funext x
    exact EuclideanSpace.real_norm_sq_eq x
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [coordinateCovariance,pow_two]
  · intro i _
    exact (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_sq

theorem coordinate_secondMoment_eq_of_covariance {d : ℕ}
    (μ ν : Measure (Coordinates d)) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (hν : MemLp (fun x : Coordinates d => x) 2 ν)
    (hcov : coordinateCovariance μ = coordinateCovariance ν) :
    (∫ x : Coordinates d, ‖x‖^2 ∂μ) = ∫ x : Coordinates d, ‖x‖^2 ∂ν := by
  rw [coordinate_secondMoment_eq_trace μ hμ,coordinate_secondMoment_eq_trace ν hν,hcov]

theorem PairLaw.boundedApproximation_coordinate_secondMoment (P : PairLaw) (n : ℕ) :
    (∫ x : Coordinates P.dim, ‖x‖^2 ∂(P.boundedApproximation n).law) =
      ∫ x : Coordinates P.dim, ‖x‖^2 ∂P.law := by
  exact coordinate_secondMoment_eq_of_covariance _ _ (P.boundedApproximation n).memLp_coordinates
    P.memLp_coordinates (P.boundedApproximation_covariance n)

theorem DiagonalLaw.boundedApproximation_coordinate_secondMoment (D : DiagonalLaw) (n : ℕ) :
    (∫ x : Coordinates D.dim, ‖x‖^2 ∂(D.boundedApproximation n).law) =
      ∫ x : Coordinates D.dim, ‖x‖^2 ∂D.law := by
  exact coordinate_secondMoment_eq_of_covariance _ _ (D.boundedApproximation n).memLp_coordinates
    D.memLp_coordinates (D.boundedApproximation_covariance n)

end EllipticLaw
