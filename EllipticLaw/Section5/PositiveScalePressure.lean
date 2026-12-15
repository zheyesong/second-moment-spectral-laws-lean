module

public import EllipticLaw.Section5.UnitRadialRealization

/-! # Positive variance scaling of the scalar permanent pressure -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem scalarPermanentPressure_positive_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) {M : ℝ} (hM : 0 < M) (t : ℝ) :
    scalarPermanentPressure (fun i j => M * S i j) t =
      Real.log M + scalarPermanentPressure S (t - Real.log M) := by
  have hMat : activityMatrix (fun i j => M * S i j) (fun _ => Real.exp t) =
      M • activityMatrix S (fun _ => Real.exp (t - Real.log M)) := by
    funext i j
    simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Real.exp_sub, Real.exp_log hM]
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> field_simp <;> ring
  have hp := activity_permanent_pos S (fun _ => Real.exp (t - Real.log M)) hS
    (fun _ => Real.exp_pos _)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold scalarPermanentPressure
  rw [hMat, Matrix.permanent_smul, Real.log_mul (by positivity) hp.ne', Real.log_pow]
  field_simp
  <;> ring

end EllipticLaw.Section5
