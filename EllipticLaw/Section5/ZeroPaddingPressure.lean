module

public import EllipticLaw.Section5.ZeroPaddingPermanent

/-! # Variance bounds and scalar pressure after zero padding -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem zeroPaddedProfile_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ zeroPaddedProfile (κ := κ) S i j := by
  intro i j
  cases i <;> cases j <;> first | exact hS _ _ | exact le_rfl

theorem zeroPaddedProfile_entry_bound (S : Profile ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ i j, S i j ≤ ε) : ∀ i j, zeroPaddedProfile (κ := κ) S i j ≤ ε := by
  intro i j
  cases i <;> cases j <;> first | exact hS _ _ | exact hε

theorem zeroPaddedProfile_row_bound (S : Profile ι) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i, (∑ j, S i j) ≤ M) : ∀ i, (∑ j, zeroPaddedProfile (κ := κ) S i j) ≤ M := by
  intro i
  cases i with
  | inl a => simpa only [Fintype.sum_sum_type, zeroPaddedProfile, Finset.sum_const_zero, add_zero] using hS a
  | inr b => simpa only [Fintype.sum_sum_type, zeroPaddedProfile, Finset.sum_const_zero, add_zero] using hM

theorem zeroPaddedProfile_column_bound (S : Profile ι) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ j, (∑ i, S i j) ≤ M) : ∀ j, (∑ i, zeroPaddedProfile (κ := κ) S i j) ≤ M := by
  intro j
  cases j with
  | inl b => simpa only [Fintype.sum_sum_type, zeroPaddedProfile, Finset.sum_const_zero, add_zero] using hS b
  | inr b => simpa only [Fintype.sum_sum_type, zeroPaddedProfile, Finset.sum_const_zero, add_zero] using hM

theorem zeroPadded_scalar_pressure [Nonempty ι] (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (t : ℝ) :
    scalarPermanentPressure (zeroPaddedProfile (κ := κ) S) t =
      (1 - (Fintype.card κ : ℝ) / (Fintype.card ι + Fintype.card κ : ℝ)) *
        scalarPermanentPressure S t +
      ((Fintype.card κ : ℝ) / (Fintype.card ι + Fintype.card κ : ℝ)) * t := by
  have hPos := activity_permanent_pos S (fun _ => Real.exp t) hS (fun _ => Real.exp_pos t)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hTotal : (0 : ℝ) < Fintype.card ι + Fintype.card κ := by positivity
  unfold scalarPermanentPressure
  rw [permanent_zeroPadded_activity, Real.log_mul hPos.ne' (by positivity),
    Real.log_pow, Real.log_exp, Fintype.card_sum, Nat.cast_add]
  field_simp
  <;> ring

end EllipticLaw.Section5
