module

public import EllipticLaw.Appendix.UniformCubeProduct

/-! # Appendix A.5: the exact covariance of a uniform cube -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniformCube_coordinate_square (d : ℕ) {R : ℝ} (hR : 0 < R) (i : Fin d) :
    (∫ x : Coordinates d, (x i) ^ 2 ∂uniformCube d R) = R ^ 2 / 3 := by
  have := uniformInterval_probability hR
  have h := integral_map (μ := uniformCube d R) (f := fun x : Fin d → ℝ => (x i) ^ 2)
    (PiLp.volume_preserving_ofLp (Fin d)).measurable.aemeasurable
      (((continuous_apply i).pow 2).aestronglyMeasurable)
  rw [uniformCube_ofLp_map d hR] at h
  calc
    (∫ x : Coordinates d, (x i) ^ 2 ∂uniformCube d R) =
        ∫ x : Fin d → ℝ, (x i) ^ 2 ∂Measure.pi (fun _ : Fin d => uniformInterval R) := h.symm
    _ = ∫ x : ℝ, x ^ 2 ∂uniformInterval R :=
      integral_comp_eval (μ := fun _ : Fin d => uniformInterval R) (i := i)
        (f := fun x : ℝ => x ^ 2) (by fun_prop)
    _ = _ := uniformInterval_second_moment hR

theorem uniformCube_coordinate_cross (d : ℕ) {R : ℝ} (hR : 0 < R) {i j : Fin d} (hij : i ≠ j) :
    (∫ x : Coordinates d, x i * x j ∂uniformCube d R) = 0 := by
  have := uniformInterval_probability hR
  have h := integral_map (μ := uniformCube d R) (f := fun x : Fin d → ℝ => x i * x j)
    (PiLp.volume_preserving_ofLp (Fin d)).measurable.aemeasurable
      (((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable)
  rw [uniformCube_ofLp_map d hR] at h
  rw [← h]
  have hi := iIndepFun_pi (μ := fun _ : Fin d => uniformInterval R)
    (X := fun _ => (fun x : ℝ => x)) (fun _ => measurable_id.aemeasurable)
  have he := (hi.indepFun hij).integral_mul_eq_mul_integral
    (continuous_apply i).aestronglyMeasurable (continuous_apply j).aestronglyMeasurable
  have he' : (∫ x : Fin d → ℝ, x i * x j ∂Measure.pi (fun _ : Fin d => uniformInterval R)) =
      (∫ x : Fin d → ℝ, x i ∂Measure.pi (fun _ : Fin d => uniformInterval R)) *
      (∫ x : Fin d → ℝ, x j ∂Measure.pi (fun _ : Fin d => uniformInterval R)) := by
    convert! he using 1
  rw [he', integral_eval, integral_eval, uniformInterval_first_moment hR, mul_zero]

theorem uniformCube_covariance (d : ℕ) {R : ℝ} (hR : 0 < R) :
    coordinateCovariance (uniformCube d R) = (R ^ 2 / 3) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [coordinateCovariance, pow_two, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
      uniformCube_coordinate_square d hR i
  · simpa only [coordinateCovariance, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using
      uniformCube_coordinate_cross d hR hij

end EllipticLaw
