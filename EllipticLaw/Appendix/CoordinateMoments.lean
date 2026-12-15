module

public import EllipticLaw.Appendix.PairNondegeneracy
public import EllipticLaw.Appendix.Covariance

/-! # Appendix A.3--A.5: moments in faithful real support coordinates -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

theorem PairLaw.memLp_joint (P : PairLaw) : MemLp (fun x => (P.U x, P.V x)) 2 P.law := by
  have hu := P.memLp_U.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
  have hv := P.memLp_V.continuousLinearMap_comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have h := hu.add hv
  have he : ((fun x => (ContinuousLinearMap.inl ℝ ℂ ℂ) (P.U x)) +
      (fun x => (ContinuousLinearMap.inr ℝ ℂ ℂ) (P.V x))) = (fun x => (P.U x, P.V x)) := by
    funext x
    simp
  rw [he] at h
  exact h

theorem PairLaw.memLp_coordinates (P : PairLaw) : MemLp (fun x : Coordinates P.dim => x) 2 P.law := by
  let F : Coordinates P.dim →ₗ[ℝ] ℂ × ℂ := P.U.prod P.V
  have hf : F.ker = ⊥ := LinearMap.ker_eq_bot.mpr P.faithful
  have h := P.memLp_joint.continuousLinearMap_comp F.leftInverse.toContinuousLinearMap
  have he : (fun x => F.leftInverse.toContinuousLinearMap (P.U x, P.V x)) =
      (fun x : Coordinates P.dim => x) := by
    funext x
    exact LinearMap.leftInverse_apply_of_inj hf x
  rw [he] at h
  exact h

theorem DiagonalLaw.memLp_coordinates (D : DiagonalLaw) :
    MemLp (fun x : Coordinates D.dim => x) 2 D.law := by
  have hf : D.label.ker = ⊥ := LinearMap.ker_eq_bot.mpr D.faithful
  have h := D.memLp_label.continuousLinearMap_comp D.label.leftInverse.toContinuousLinearMap
  have he : (fun x => D.label.leftInverse.toContinuousLinearMap (D.label x)) =
      (fun x : Coordinates D.dim => x) := by
    funext x
    exact LinearMap.leftInverse_apply_of_inj hf x
  rw [he] at h
  exact h

theorem PairLaw.memLp_realCoordinate (P : PairLaw) (i : Fin P.dim) :
    MemLp (fun x : Coordinates P.dim => x i) 2 P.law := by
  exact P.memLp_coordinates.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem DiagonalLaw.memLp_realCoordinate (D : DiagonalLaw) (i : Fin D.dim) :
    MemLp (fun x : Coordinates D.dim => x i) 2 D.law := by
  exact D.memLp_coordinates.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem PairLaw.memLp_realProjection (P : PairLaw) (a : Coordinates P.dim) :
    MemLp (fun x => inner ℝ a x) 2 P.law :=
  P.memLp_coordinates.continuousLinearMap_comp (innerSL ℝ a)

theorem DiagonalLaw.memLp_realProjection (D : DiagonalLaw) (a : Coordinates D.dim) :
    MemLp (fun x => inner ℝ a x) 2 D.law :=
  D.memLp_coordinates.continuousLinearMap_comp (innerSL ℝ a)

theorem PairLaw.integrable_realCoordinateProduct (P : PairLaw) (i j : Fin P.dim) :
    Integrable (fun x : Coordinates P.dim => x i * x j) P.law :=
  (P.memLp_realCoordinate i).integrable_mul (P.memLp_realCoordinate j)

theorem DiagonalLaw.integrable_realCoordinateProduct (D : DiagonalLaw) (i j : Fin D.dim) :
    Integrable (fun x : Coordinates D.dim => x i * x j) D.law :=
  (D.memLp_realCoordinate i).integrable_mul (D.memLp_realCoordinate j)

theorem PairLaw.centered_coordinates (P : PairLaw) : (∫ x : Coordinates P.dim, x ∂P.law) = 0 := by
  let F : Coordinates P.dim →ₗ[ℝ] ℂ × ℂ := P.U.prod P.V
  have hf : F.ker = ⊥ := LinearMap.ker_eq_bot.mpr P.faithful
  have h := F.leftInverse.toContinuousLinearMap.integral_comp_comm (P.integrable_U.prodMk P.integrable_V)
  have he : (fun x => F.leftInverse.toContinuousLinearMap (P.U x, P.V x)) =
      (fun x : Coordinates P.dim => x) := by
    funext x
    exact LinearMap.leftInverse_apply_of_inj hf x
  rw [he, integral_pair P.integrable_U P.integrable_V, P.centered_U, P.centered_V] at h
  exact h.trans (map_zero _)

theorem DiagonalLaw.centered_coordinates (D : DiagonalLaw) : (∫ x : Coordinates D.dim, x ∂D.law) = 0 := by
  have hf : D.label.ker = ⊥ := LinearMap.ker_eq_bot.mpr D.faithful
  have h := D.label.leftInverse.toContinuousLinearMap.integral_comp_comm D.integrable_label
  have he : (fun x => D.label.leftInverse.toContinuousLinearMap (D.label x)) =
      (fun x : Coordinates D.dim => x) := by
    funext x
    exact LinearMap.leftInverse_apply_of_inj hf x
  rw [he, D.centered] at h
  exact h.trans (map_zero _)

theorem PairLaw.centered_realCoordinate (P : PairLaw) (i : Fin P.dim) :
    (∫ x : Coordinates P.dim, x i ∂P.law) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (P.memLp_coordinates.integrable (by norm_num))
  rw [P.centered_coordinates, map_zero] at h
  exact h

theorem DiagonalLaw.centered_realCoordinate (D : DiagonalLaw) (i : Fin D.dim) :
    (∫ x : Coordinates D.dim, x i ∂D.law) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (D.memLp_coordinates.integrable (by norm_num))
  rw [D.centered_coordinates, map_zero] at h
  exact h

end EllipticLaw
