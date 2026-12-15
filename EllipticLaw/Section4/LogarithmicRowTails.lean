module

public import EllipticLaw.Section4.RowColumnNormalization

/-! # The logarithmic row-tail hypothesis (4.2) and the bounded-cost criterion (4.6) -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def averageLogRows (S : Profile ι) (r : ℝ) : ℝ :=
  (∑ i, Real.log (1 + rowVarianceSum S i / r ^ 2)) / Fintype.card ι

theorem averageLogRows_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (r : ℝ) :
    0 ≤ averageLogRows S r := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (rowVarianceSum_nonneg S hS i) (sq_nonneg r)))

theorem averageLogRows_le_total_variance [Nonempty ι] (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {r : ℝ} (hr : 0 < r) {C : ℝ} (hC : (∑ i, rowVarianceSum S i) ≤ C * Fintype.card ι) :
    averageLogRows S r ≤ C / r ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ i, Real.log (1 + rowVarianceSum S i / r ^ 2)) ≤ (∑ i, rowVarianceSum S i) / r ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hd : 0 ≤ rowVarianceSum S i / r ^ 2 := div_nonneg (rowVarianceSum_nonneg S hS i) (sq_nonneg r)
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + rowVarianceSum S i / r ^ 2)
    linarith
  calc
    _ ≤ ((C * Fintype.card ι) / r ^ 2) / Fintype.card ι :=
      div_le_div_of_nonneg_right (hsum.trans (div_le_div_of_nonneg_right hC (sq_nonneg r))) hn.le
    _ = _ := by field_simp

theorem averageLogRows_scale_comparison [Nonempty ι] (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {r : ℝ} (hr : 1 ≤ r) : averageLogRows S 1 ≤ 2 * Real.log r + averageLogRows S r := by
  have hr0 : 0 < r := by linarith
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrow (i : ι) : Real.log (1 + rowVarianceSum S i) ≤
      2 * Real.log r + Real.log (1 + rowVarianceSum S i / r ^ 2) := by
    have hd := rowVarianceSum_nonneg S hS i
    have he : r ^ 2 * (1 + rowVarianceSum S i / r ^ 2) = r ^ 2 + rowVarianceSum S i := by
      field_simp
    have hb : 1 + rowVarianceSum S i ≤ r ^ 2 * (1 + rowVarianceSum S i / r ^ 2) := by
      rw [he]
      nlinarith
    have hh := Real.log_le_log (by linarith : 0 < 1 + rowVarianceSum S i) hb
    rw [Real.log_mul (pow_ne_zero 2 hr0.ne') (by positivity), Real.log_pow] at hh
    simpa using hh
  unfold averageLogRows
  simp only [one_pow, div_one]
  calc
    _ ≤ (∑ i, (2 * Real.log r + Real.log (1 + rowVarianceSum S i / r ^ 2))) / Fintype.card ι :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hrow i)) hn.le
    _ = _ := by rw [Finset.sum_add_distrib]; simp; field_simp

structure GeneralProfileSequence where
  S : (n : ℕ) → Profile (Fin (n + 1))
  nonneg : ∀ n i j, 0 ≤ S n i j

def VanishingMaxEntry (S : GeneralProfileSequence) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n i j, S.S n i j ≤ ε n) ∧ Tendsto ε atTop (nhds 0)

/-- The positive-radius epsilon formulation of the iterated limit in (4.2). -/
def HasLogarithmicRowTails (S : GeneralProfileSequence) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r →
    ∀ᶠ n in atTop, averageLogRows (S.S n) r ≤ δ

/-- The uniform logarithmic row average in (4.6). -/
def HasBoundedLogRowAverage (S : GeneralProfileSequence) : Prop :=
  BddAbove (Set.range (fun n => averageLogRows (S.S n) 1))

theorem bounded_average_variance_implies_row_tails (S : GeneralProfileSequence)
    {C : ℝ} (hC : 0 ≤ C) (hvar : ∀ n, (∑ i, rowVarianceSum (S.S n) i) ≤ C * (n + 1 : ℝ)) :
    HasLogarithmicRowTails S := by
  intro δ hδ
  let R := Real.sqrt (C / δ) + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Real.sqrt_nonneg (C / δ)]
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have hsq : C / δ ≤ r ^ 2 := by
    have hh := Real.sq_sqrt (div_nonneg hC hδ.le)
    have hs := Real.sqrt_nonneg (C / δ)
    dsimp [R] at hr
    nlinarith
  have hbound : C / r ^ 2 ≤ δ := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    have hh := (div_le_iff₀ hδ).mp hsq
    nlinarith
  exact Filter.Eventually.of_forall (fun n =>
    (averageLogRows_le_total_variance (S.S n) (S.nonneg n) hr0 (by simpa using hvar n)).trans hbound)

theorem row_tails_imply_bounded_log_row_average (S : GeneralProfileSequence)
    (h : HasLogarithmicRowTails S) : HasBoundedLogRowAverage S := by
  obtain ⟨R, hR, htail⟩ := h 1 (by norm_num)
  have he : ∀ᶠ n in atTop, averageLogRows (S.S n) 1 ≤ 2 * Real.log R + 1 := by
    filter_upwards [htail R le_rfl] with n hn
    have hh := averageLogRows_scale_comparison (S.S n) (S.nonneg n) hR
    linarith
  exact (show atTop.IsBoundedUnder (· ≤ ·) (fun n => averageLogRows (S.S n) 1) from ⟨_, he⟩).bddAbove_range

def GeneralProfileSequence.rescale (S : GeneralProfileSequence)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) : GeneralProfileSequence where
  S := fun n => rescaleProfile (S.S n) (r n) (c n)
  nonneg := fun n => rescaleProfile_nonneg (S.S n) (S.nonneg n) _ _

theorem vanishingMaxEntry_rescale (S : GeneralProfileSequence) (h : VanishingMaxEntry S)
    (r c : (n : ℕ) → Fin (n + 1) → ℝ) (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i) :
    VanishingMaxEntry (S.rescale r c) := by
  obtain ⟨ε, he, hlim⟩ := h
  exact ⟨ε, fun n i j => (rescaleProfile_le (S.S n) (S.nonneg n) _ _ (hr n) (hc n) i j).trans (he n i j), hlim⟩

end EllipticLaw.Section4
