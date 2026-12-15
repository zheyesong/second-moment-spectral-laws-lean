module

public import EllipticLaw.Section4.FiniteRadialDysonPressure
public import EllipticLaw.Section4.CircularPressureTarget

/-! # Exact circular Dyson potential for every doubly stochastic finite profile -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zeroHeightDysonPotential_substochastic_upper (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, (∑ j, S i j) ≤ 1)
    {q : ℝ} (hq : 0 < q) :
    zeroHeightDysonPotential S (fun _ => q) hS (fun _ => hq) ≤
      (Fintype.card ι : ℝ) * (q - 1) := by
  obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S (fun _ => q) hS (fun _ => hq)
  rw [← he, edgeVariationalFunctional_row_formula]
  have hrow (i : ι) :
      (∑ j, x i j * Real.log (S i j)) - (∑ j, x i j * Real.log (x i j)) +
        (∑ j, x i j) * Real.log (∑ j, x i j) +
        (1 - ∑ j, x i j) * (Real.log q - Real.log (1 - ∑ j, x i j)) - ∑ j, x i j ≤ q - 1 := by
    have hl := supported_log_sum_upper (x i) (S i) (hx.nonneg i) (hS i) (hx.supported i)
      zero_lt_one (hRows i)
    have hs := scalar_monomer_entropy_upper (hx.row_le_one i) hq zero_lt_one
    simp only [Real.log_one, mul_zero, div_one] at hl hs
    linarith
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)

theorem stochastic_edge_trial_value (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, ∑ j, S i j = 1)
    (hCols : ∀ j, ∑ i, S i j = 1) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    AdmissibleEdgeProfile S (fun i j => (1 - q) * S i j) ∧
      edgeVariationalFunctional S (fun _ => q) (fun i j => (1 - q) * S i j) =
        (Fintype.card ι : ℝ) * (q - 1) := by
  let r := 1 - q
  have hr : 0 < r := sub_pos.mpr hq1
  have hrow (i : ι) : (∑ j, r * S i j) = r := by rw [← Finset.mul_sum, hRows i, mul_one]
  have hcol (j : ι) : (∑ i, r * S i j) = r := by rw [← Finset.mul_sum, hCols j, mul_one]
  constructor
  · exact {
      nonneg := fun i j => mul_nonneg hr.le (hS i j)
      supported := fun i j hij => by rw [hij, mul_zero]
      balanced := fun i => by rw [hrow, hcol]
      row_le_one := fun i => by rw [hrow]; dsimp [r]; linarith }
  · have hlog (i : ι) :
        (∑ j, r * S i j * Real.log (r * S i j)) =
          r * Real.log r + ∑ j, r * S i j * Real.log (S i j) := by
      have he (j : ι) : r * S i j * Real.log (r * S i j) =
          r * S i j * Real.log r + r * S i j * Real.log (S i j) := by
        by_cases hs : S i j = 0
        · simp only [hs, mul_zero, zero_mul, add_zero]
        · rw [Real.log_mul hr.ne' hs]
          ring
      simp_rw [he]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hrow]
    rw [edgeVariationalFunctional_row_formula]
    change (∑ i, ((∑ j, r * S i j * Real.log (S i j)) -
      (∑ j, r * S i j * Real.log (r * S i j)) +
      (∑ j, r * S i j) * Real.log (∑ j, r * S i j) +
      (1 - ∑ j, r * S i j) * (Real.log q - Real.log (1 - ∑ j, r * S i j)) -
      ∑ j, r * S i j)) = _
    simp_rw [hrow, hlog]
    have he : 1 - r = q := by dsimp [r]; ring
    simp only [he, sub_self, mul_zero, add_zero]
    have ht (i : ι) :
        (∑ j, r * S i j * Real.log (S i j)) -
          (r * Real.log r + ∑ j, r * S i j * Real.log (S i j)) + r * Real.log r - r = q - 1 := by
      dsimp [r]
      ring
    simp_rw [ht]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem zeroHeightDysonPotential_stochastic (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, ∑ j, S i j = 1)
    (hCols : ∀ j, ∑ i, S i j = 1) {q : ℝ} (hq : 0 < q) :
    zeroHeightDysonPotential S (fun _ => q) hS (fun _ => hq) =
      (Fintype.card ι : ℝ) * (if q ≤ 1 then q - 1 else Real.log q) := by
  by_cases hq1 : q < 1
  · rw [if_pos hq1.le]
    apply le_antisymm
    · exact zeroHeightDysonPotential_substochastic_upper S hS (fun i => (hRows i).le) hq
    · obtain ⟨hx, he⟩ := stochastic_edge_trial_value S hS hRows hCols hq hq1
      rw [← he]
      exact zeroHeightDysonPotential_variational_upper hS (fun _ => hq) hx
  · have he := zeroHeightDysonPotential_eq_log_of_row_bound S (fun _ => q) hS (fun _ => hq)
      (fun i => (hRows i).le.trans (not_lt.mp hq1))
    rw [he]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hq' : q ≤ 1
    · have hqe : q = 1 := le_antisymm hq' (not_lt.mp hq1)
      simp only [hqe, le_refl, if_true, sub_self, Real.log_one, mul_zero]
    · rw [if_neg hq']

theorem finiteRadialDysonPressure_stochastic [Nonempty ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hRows : ∀ i, ∑ j, S i j = 1)
    (hCols : ∀ j, ∑ i, S i j = 1) (t : ℝ) :
    finiteRadialDysonPressure S hS t = circularScalarPressure t := by
  unfold finiteRadialDysonPressure logActivityDysonPotential
  rw [zeroHeightDysonPotential_stochastic S hS hRows hCols (Real.exp_pos t)]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  simp only [Real.exp_le_one_iff, Real.log_exp, circularScalarPressure]

end EllipticLaw.Section5
