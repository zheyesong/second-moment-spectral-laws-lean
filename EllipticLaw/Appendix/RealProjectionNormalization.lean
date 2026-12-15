module

public import EllipticLaw.Appendix.CoefficientPointwiseBounds

/-! # Unit directions for real coordinate rows, including zero rows -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realRowEnergy {d : ℕ} (a : Fin d → ℝ) : ℝ := ∑ i, (a i)^2

def realCoordinateProjection {d : ℕ} (a : Fin d → ℝ) (x : Coordinates d) : ℝ :=
  ∑ i, a i*x i

theorem realRowEnergy_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ realRowEnergy a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem realRowEnergy_eq_complex {d : ℕ} (a : Fin d → ℝ) :
    realRowEnergy a = coefficientEnergy (fun i => (a i : ℂ)) := by
  simp only [realRowEnergy,coefficientEnergy,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem realCoordinateProjection_complex {d : ℕ} (a : Fin d → ℝ) (x : Coordinates d) :
    (realCoordinateProjection a x : ℂ) = coordinateLinearForm (fun i => (a i : ℂ)) (fun i => x i) := by
  simp only [realCoordinateProjection,coordinateLinearForm,Complex.ofReal_sum,Complex.ofReal_mul]

theorem realCoordinateProjection_square_bound {d : ℕ} (a : Fin d → ℝ) (x : Coordinates d) :
    realCoordinateProjection a x ^ 2 ≤ realRowEnergy a * ‖x‖^2 := by
  have hh := coordinateLinearForm_norm_sq_le (fun i => (a i : ℂ)) x
  rw [← realCoordinateProjection_complex,← realRowEnergy_eq_complex,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at hh
  exact hh

theorem real_row_unit_decomposition {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    ∃ (r : ℝ) (l : Fin d → ℝ), 0 ≤ r ∧ r^2 = realRowEnergy a ∧
      realRowEnergy l = 1 ∧ ∀ x : Coordinates d,
        realCoordinateProjection a x = r * realCoordinateProjection l x := by
  classical
  by_cases hz : realRowEnergy a = 0
  · let l : Fin d → ℝ := Pi.single ⟨0,hd⟩ 1
    refine ⟨0,l,le_rfl,by simp [hz],?_,?_⟩
    · simp [realRowEnergy,l,Pi.single_apply]
    · intro x
      have hh := realCoordinateProjection_square_bound a x
      rw [hz,zero_mul] at hh
      have he : realCoordinateProjection a x = 0 := by nlinarith
      simp [he]
  · have he : 0 < realRowEnergy a := lt_of_le_of_ne (realRowEnergy_nonneg a) (Ne.symm hz)
    let r := Real.sqrt (realRowEnergy a)
    have hr : 0 < r := Real.sqrt_pos.mpr he
    have hrsq : r^2 = realRowEnergy a := Real.sq_sqrt he.le
    let l : Fin d → ℝ := fun i => a i/r
    refine ⟨r,l,hr.le,hrsq,?_,?_⟩
    · dsimp [realRowEnergy,l]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      change realRowEnergy a/r^2 = 1
      rw [hrsq,div_self he.ne']
    · intro x
      dsimp [realCoordinateProjection,l]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp

end EllipticLaw
