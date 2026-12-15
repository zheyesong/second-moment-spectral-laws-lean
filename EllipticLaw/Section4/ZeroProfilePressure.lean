module

public import EllipticLaw.Section4.FockPermanentComparison

/-! # The zero profile has exactly the logarithmic potential of a unit atom at zero -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem permanentPressure_zeroProfile_zeroField (z : ℂ) :
    permanentPressure (0 : Profile ι) (fun _ => 0) z = Real.log ‖z‖ := by
  unfold permanentPressure activityMatrix
  rw [zero_add, Matrix.permanent_diagonal]
  simp only [diagonalActivity, sub_zero, Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  <;> ring

theorem measureLogPotential_dirac_zero (z : ℂ) :
    measureLogPotential (Measure.dirac (0 : ℂ)) z = Real.log ‖z‖ := by
  simp [measureLogPotential]

end EllipticLaw.Section4
