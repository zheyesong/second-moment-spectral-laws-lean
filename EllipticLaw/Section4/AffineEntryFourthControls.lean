module

public import EllipticLaw.Section4.ScalarEntryMoments
public import EllipticLaw.Section4.RowFourthControls
public import EllipticLaw.Section4.ReferenceFourthProfile

/-! # Scalar fourth-moment controls for the actual shifted independent entries -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affineEntryFamily (S : Profile ι) (b : ι → ℂ) (i j : ι) (u : ℂ) : ℂ :=
  (if j = i then b i else 0) + (-(Real.sqrt (S i j) : ℂ)) * u

theorem negative_sqrt_norm_square {s : ℝ} (hs : 0 ≤ s) : ‖(-(Real.sqrt s : ℂ))‖ ^ 2 = s := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]

theorem negative_sqrt_norm_fourth {s : ℝ} (hs : 0 ≤ s) : ‖(-(Real.sqrt s : ℂ))‖ ^ 4 = s ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, negative_sqrt_norm_square hs]

theorem affineEntryFamily_secondMoment (L : CenteredUnitLaw) (S : Profile ι) (b : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (i j : ι) :
    (∫ u, ‖affineEntryFamily S b i j u‖ ^ 2 ∂L.law) =
      activityMatrix S (fun i => ‖b i‖ ^ 2) i j := by
  unfold affineEntryFamily
  rw [L.affine_secondMoment, negative_sqrt_norm_square (hS i j)]
  by_cases hji : j = i
  · subst j
    simp only [ite_true, activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq]
    ring
  · simp [hji, Ne.symm hji, activityMatrix, Matrix.diagonal_apply]

theorem affineEntryFamily_fourthMoment_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : (∫ u : ℂ, u * conj u ^ 2 ∂L.law) = 0)
    (S : Profile ι) (b : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (i j : ι) :
    (∫ u, ‖affineEntryFamily S b i j u‖ ^ 4 ∂L.law) ≤
      if j = i then ‖b i‖ ^ 4 + 6 * ‖b i‖ ^ 2 * S i i +
        (∫ u, ‖u‖ ^ 4 ∂L.law) * S i i ^ 2
      else (∫ u, ‖u‖ ^ 4 ∂L.law) * S i j ^ 2 := by
  have hh := bounded_affine_fourth_moment_bound L hR hThird
    (if j = i then b i else 0) (-(Real.sqrt (S i j) : ℂ))
  rw [negative_sqrt_norm_square (hS i j), negative_sqrt_norm_fourth (hS i j)] at hh
  by_cases hji : j = i
  · subst j
    simpa only [affineEntryFamily, ite_true, mul_comm] using! hh
  · simpa only [affineEntryFamily, if_neg hji, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_comm] using! hh

theorem raw_reference_fourth_identity (S : Profile ι) (b : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j)
    (hb : ∀ i, b i ≠ 0) (k : ℝ) (i j : ι) :
    referenceFourthProfile S (fun i => ‖b i‖ ^ 2) k i j *
        activityMatrix S (fun i => ‖b i‖ ^ 2) i j ^ 2 =
      if j = i then ‖b i‖ ^ 4 + 6 * ‖b i‖ ^ 2 * S i i + k * S i i ^ 2 else k * S i j ^ 2 := by
  by_cases hji : j = i
  · subst j
    have hpos : 0 < ‖b i‖ ^ 2 + S i i := add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (norm_pos_iff.mpr (hb i))) (hS i i)
    simp only [referenceFourthProfile, activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq,
      ite_true, diagonalReferenceRatio]
    field_simp [hpos.ne']
    ring
  · simp only [referenceFourthProfile, if_neg (Ne.symm hji), if_neg hji,
      activityMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ (Ne.symm hji), add_zero]

theorem affineEntryFamily_fourth_controls (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (S : Profile ι) (b : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (hb : ∀ i, b i ≠ 0) (i : ι) :
    RowFourthControls (fun _ : ι => L.law) (affineEntryFamily S b i) i
      (activityMatrix S (fun i => ‖b i‖ ^ 2) i)
      (referenceFourthProfile S (fun i => ‖b i‖ ^ 2) (∫ u, ‖u‖ ^ 4 ∂L.law) i) := by
  have hq (i : ι) : 0 < ‖b i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hb i))
  refine ⟨activityMatrix_nonneg S _ hS (fun i => (hq i).le) i,
    fun j => (le_trans zero_le_one (referenceFourthProfile_one_le S _ hS hq (L.fourthMoment_one_le hR) i j)), ?_, ?_, ?_, ?_⟩
  · intro j a d
    exact bounded_complex_affine_mixed_integrable L.law hR _ _ a d
  · intro j hji a d had
    simpa only [affineEntryFamily, if_neg hji, zero_add] using!
      centered_third_scaled_mixed_zero L hThird (-(Real.sqrt (S i j) : ℂ)) a d had
  · intro j a d had
    have hh := bounded_complex_affine_mixed_norm_bound L.law hR
      (if j = i then b i else 0) (-(Real.sqrt (S i j) : ℂ)) a d
    rw [had] at hh
    exact hh.trans_eq (affineEntryFamily_secondMoment L S b hS i j)
  · intro j a d had
    have hh := bounded_complex_affine_mixed_norm_bound L.law hR
      (if j = i then b i else 0) (-(Real.sqrt (S i j) : ℂ)) a d
    rw [had] at hh
    have ht : (∫ u : ℂ, u * conj u ^ 2 ∂L.law) = 0 := by
      simpa only [pow_one] using hThird 1 2 (by decide)
    exact hh.trans ((affineEntryFamily_fourthMoment_bound L hR ht S b hS i j).trans_eq
      (raw_reference_fourth_identity S b hS hb _ i j).symm)

end EllipticLaw.Section4
