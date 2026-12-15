module

public import EllipticLaw.Appendix.DyadicProjectionLimit

/-! # Uniform fourth-power integrability of block projection characteristic functions -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem geometric_fourth_weight_ratio (j : ℕ) :
    (1 / 8 : ℝ) ^ j / ((3 / 4 : ℝ) ^ j) ^ 3 = (8 / 27 : ℝ) ^ j := by
  have he : ((3 / 4 : ℝ) ^ j) ^ 3 = ((3 / 4 : ℝ) ^ 3) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [he, ← div_pow]
  norm_num

theorem coordinate_projection_fourth_window_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 → ∀ r : ℝ, 0 < r →
      (∫ t in Set.Icc (-r) r, ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ 4) ≤ A := by
  obtain ⟨K, hK, hPiece⟩ := dyadic_projection_fourth_bounds (D := D) hM
  let A := 64 * K * (27 / 19)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n hn μ _ hd hi hm l hl r hr
  let ν := volume.restrict (Set.Icc (-r) r)
  let w : ℕ → ℝ := fun j => (3 / 4 : ℝ) ^ j
  have htrunc (N : ℕ) :
      (∫ t in Set.Icc (-r) r, ‖charFun ((μ.restrict (realCoordinateCube (n + 1) ((2 : ℝ) ^ N))).map
        (realCoordinateForm l)) t‖ ^ 4) ≤ A := by
    have hw : ∀ j ∈ Finset.range (N + 1), 0 < w j := fun _ _ => by dsimp [w]; positivity
    have hW : 0 < ∑ j ∈ Finset.range (N + 1), w j := by
      have hh := Finset.single_le_sum (s := Finset.range (N + 1)) (f := w)
        (fun j _ => (hw j (by assumption)).le) (by simp : 0 ∈ Finset.range (N + 1))
      simp only [w, pow_zero] at hh
      linarith
    have hW4 : (∑ j ∈ Finset.range (N + 1), w j) ≤ 4 :=
      finite_geometric_sum_le (by norm_num) (by norm_num) (by norm_num) (N + 1)
    have hsum : (∑ j ∈ Finset.range (N + 1),
        (∫ t, ‖charFun (dyadicProjectionPiece μ l j) t‖ ^ 4 ∂ν) / w j ^ 3) ≤
        K * ∑ j ∈ Finset.range (N + 1), (8 / 27 : ℝ) ^ j := by
      calc
        _ ≤ ∑ j ∈ Finset.range (N + 1), (K * (1 / 8 : ℝ) ^ j) / w j ^ 3 := by
          apply Finset.sum_le_sum
          intro j hj
          exact div_le_div_of_nonneg_right (hPiece hn μ hd hi hm l hl j r hr) (by dsimp [w]; positivity)
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [w]
          rw [mul_div_assoc, geometric_fourth_weight_ratio]
    have hwInt := weighted_fourth_integral_sum_bound ν (Finset.range (N + 1)) w
      (fun j t => charFun (dyadicProjectionPiece μ l j) t) hw hW
      (fun j _ => by fun_prop) (fun j _ => characteristic_fourth_integrable_finite_measure _ ν)
    have hW3 : (∑ j ∈ Finset.range (N + 1), w j) ^ 3 ≤ 64 := by
      have hh := pow_le_pow_left₀ hW.le hW4 3
      norm_num at hh
      exact hh
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (N + 1),
        (∫ t, ‖charFun (dyadicProjectionPiece μ l j) t‖ ^ 4 ∂ν) / w j ^ 3 := by
      apply Finset.sum_nonneg
      intro j _
      exact div_nonneg (integral_nonneg (fun _ => by positivity)) (by dsimp [w]; positivity)
    have hgeom : (∑ j ∈ Finset.range (N + 1), (8 / 27 : ℝ) ^ j) ≤ 27 / 19 :=
      finite_geometric_sum_le (by norm_num) (by norm_num) (by norm_num) (N + 1)
    calc
      _ = ∫ t, ‖∑ j ∈ Finset.range (N + 1), charFun (dyadicProjectionPiece μ l j) t‖ ^ 4 ∂ν := by
        simp_rw [dyadic_cube_charFun_eq_sum]
        rfl
      _ ≤ _ := hwInt
      _ ≤ 64 * (K * ∑ j ∈ Finset.range (N + 1), (8 / 27 : ℝ) ^ j) :=
        mul_le_mul hW3 hsum hnonneg (by norm_num)
      _ ≤ 64 * (K * (27 / 19)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hK) (by norm_num)
      _ = A := by dsimp [A]; ring
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  have hmass (N : ℕ) :
      ((μ.restrict (realCoordinateCube (n + 1) ((2 : ℝ) ^ N))).map (realCoordinateForm l)).real Set.univ ≤ 1 := by
    rw [map_measureReal_apply hf MeasurableSet.univ]
    simp only [Set.preimage_univ, measureReal_restrict_apply_univ]
    simpa only [probReal_univ] using measureReal_mono (μ := μ)
      (Set.subset_univ (realCoordinateCube (n + 1) ((2 : ℝ) ^ N)))
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun N => by fun_prop) (integrable_const 1)
    (fun N => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖charFun
        ((μ.restrict (realCoordinateCube (n + 1) ((2 : ℝ) ^ N))).map (realCoordinateForm l)) t‖ ^ 4)]
      have hh := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_charFun_le (μ := (μ.restrict (realCoordinateCube (n + 1) ((2 : ℝ) ^ N))).map
          (realCoordinateForm l)) t).trans (hmass N)) 4
      simpa only [one_pow] using hh)
    (ae_of_all _ fun t => (dyadic_cube_charFun_tendsto μ l t).norm.pow 4)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall htrunc)

theorem coordinate_projection_fourth_fourier_bound {D : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ}, n ≤ 3 →
      ∀ (μ : Measure (Fin (n + 1) → ℝ)) [IsProbabilityMeasure μ],
      μ ≤ (D : ℝ≥0∞) • volume → Integrable realCoordinateSquareSum μ →
      (∫ x, realCoordinateSquareSum x ∂μ) ≤ M →
      ∀ (l : Fin (n + 1) → ℝ), realRowEnergy l = 1 →
      Integrable (fun t => ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ 4) ∧
      (∫ t, ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ 4) ≤ A := by
  obtain ⟨A, hA, hWindow⟩ := coordinate_projection_fourth_window_bound (D := D) hM
  refine ⟨A, hA, ?_⟩
  intro n hn μ _ hd hi hm l hl
  let f : ℝ → ℝ := fun t => ‖charFun (μ.map (realCoordinateForm l)) t‖ ^ 4
  have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover : AECover volume atTop (fun k : ℕ => Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
    aecover_Icc (tendsto_neg_atTop_atBot.comp ht) ht
  have hb : ∀ k : ℕ, (∫ t in Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), f t) ≤ A := by
    intro k
    exact hWindow hn μ hd hi hm l hl _ (by positivity)
  have hfi : Integrable f := hcover.integrable_of_integral_bounded_of_nonneg_ae A
    (fun k => characteristic_fourth_integrable_finite_measure _ _)
    (ae_of_all _ fun t => by dsimp [f]; positivity) (Filter.Eventually.of_forall hb)
  refine ⟨hfi, ?_⟩
  exact le_of_tendsto (hcover.integral_tendsto_of_countably_generated hfi)
    (Filter.Eventually.of_forall hb)

end EllipticLaw
