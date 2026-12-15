module

public import EllipticLaw.Section4.DysonMassBounds
public import EllipticLaw.Section4.CanonicalDysonPotential

/-! # Normalization at large positive heights for the finite Dyson potential -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem scalar_dyson_log_denominator_bounds {q g l η M : ℝ} (hq : 0 ≤ q) (hη : 0 < η)
    (hM : 0 ≤ M) (hg : η ≤ g) (hl : η ≤ l) (hg' : g ≤ η + M / η) (hl' : l ≤ η + M / η) :
    0 ≤ Real.log (q + g * l) - 2 * Real.log η ∧
      Real.log (q + g * l) - 2 * Real.log η ≤ (q + 2 * M) / η ^ 2 + M ^ 2 / η ^ 4 := by
  have hg0 : 0 ≤ g := hη.le.trans hg
  have hl0 : 0 ≤ l := hη.le.trans hl
  have hηsq : 0 < η ^ 2 := sq_pos_of_pos hη
  have hlo : η ^ 2 ≤ q + g * l := by nlinarith [mul_le_mul hg hl hη.le hg0]
  have hd : 0 < q + g * l := hηsq.trans_le hlo
  have hhi : q + g * l ≤ q + (η + M / η) ^ 2 := by
    nlinarith [mul_le_mul hg' hl' hl0 (by positivity : 0 ≤ η + M / η)]
  have hlow := Real.log_le_log hηsq hlo
  rw [Real.log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hlow
  refine ⟨by linarith, ?_⟩
  have hu := log_tangent_upper hd hηsq
  rw [Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hhi (η ^ 2)) hηsq.le
  have he : (q + (η + M / η) ^ 2 - η ^ 2) / η ^ 2 = (q + 2 * M) / η ^ 2 + M ^ 2 / η ^ 4 := by
    field_simp
    <;> ring
  rw [he] at hdiv
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.infinity_error_bound {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    |D.finitePotential - 2 * (Fintype.card ι : ℝ) * Real.log η| ≤
      ((∑ i, q i) + (2 * (Fintype.card ι : ℝ) + 1) * dysonProfileMass S) / η ^ 2 +
        (Fintype.card ι : ℝ) * dysonProfileMass S ^ 2 / η ^ 4 := by
  let M := dysonProfileMass S
  have hM : 0 ≤ M := dysonProfileMass_nonneg S hS
  have hrow (i : ι) := scalar_dyson_log_denominator_bounds (hq i) hη hM
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (D.v_pos j).le)))
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (D.u_pos j).le)))
    ((D.g_upper hS hq hη i).trans (by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (dysonProfileMass_row S hS i) hη.le))
    ((D.l_upper hS hq hη i).trans (by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right (dysonProfileMass_column S hS i) hη.le))
  have hlo := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hrow i).1)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hrow i).2)
  have hb := D.bilinear_mass_upper hS hq hη
  have hb0 : 0 ≤ ∑ i, D.u i * (∑ j, S i j * D.v j) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (D.u_pos i).le
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (D.v_pos j).le)))
  have hC : 0 ≤ ((∑ i, q i) + 2 * (Fintype.card ι : ℝ) * M) / η ^ 2 +
      (Fintype.card ι : ℝ) * M ^ 2 / η ^ 4 := by
    apply add_nonneg
    · apply div_nonneg _ (sq_nonneg η)
      exact add_nonneg (Finset.sum_nonneg (fun i _ => hq i)) (by positivity)
    · positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlo hhi
  have hf : D.finitePotential = (∑ i, Real.log (D.denominator i)) -
      ∑ i, D.u i * (∑ j, S i j * D.v j) := by
    rw [PositiveDysonSolution.finitePotential, Finset.sum_sub_distrib]
  rw [hf]
  change _ ≤ ((∑ i, q i) + (2 * (Fintype.card ι : ℝ) + 1) * M) / η ^ 2 +
    (Fintype.card ι : ℝ) * M ^ 2 / η ^ 4
  have he : ((∑ i, q i) + (2 * (Fintype.card ι : ℝ) + 1) * M) / η ^ 2 +
      (Fintype.card ι : ℝ) * M ^ 2 / η ^ 4 =
      M / η ^ 2 + (((∑ i, q i) + 2 * (Fintype.card ι : ℝ) * M) / η ^ 2 +
        (Fintype.card ι : ℝ) * M ^ 2 / η ^ 4) := by ring
  rw [he]
  change 0 ≤ (∑ i, Real.log (D.denominator i)) - (Fintype.card ι : ℝ) * (2 * Real.log η) at hlo
  have hhi' : (∑ i, Real.log (D.denominator i)) - (Fintype.card ι : ℝ) * (2 * Real.log η) ≤
      ((∑ i, q i) + 2 * (Fintype.card ι : ℝ) * M) / η ^ 2 +
        (Fintype.card ι : ℝ) * M ^ 2 / η ^ 4 := by
    convert hhi using 1 <;> (first | rfl | ring)
  change (∑ i, D.u i * (∑ j, S i j * D.v j)) ≤ M / η ^ 2 at hb
  exact abs_le.mpr ⟨by linarith, by linarith [div_nonneg hM (sq_nonneg η)]⟩

theorem finiteDysonPotential_height_normalization (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop atTop) :
    Tendsto (fun n => finiteDysonPotential S q hS hq (hη n) -
      2 * (Fintype.card ι : ℝ) * Real.log (η n)) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound (n : ℕ) := (canonicalPositiveDysonSolution S q hS hq (hη n)).infinity_error_bound hS hq (hη n)
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hlim
  have hh := ((hi.pow 2).const_mul ((∑ i, q i) + (2 * (Fintype.card ι : ℝ) + 1) * dysonProfileMass S)).add
    ((hi.pow 4).const_mul ((Fintype.card ι : ℝ) * dysonProfileMass S ^ 2))
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_pow (by norm_num : (4 : ℕ) ≠ 0),
    mul_zero, add_zero] at hh
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hh
  simpa only [Real.norm_eq_abs, finiteDysonPotential, div_eq_mul_inv, inv_pow, Function.comp_apply] using hbound n

end EllipticLaw.Section4
