module
public import EllipticLaw.Section4.ExceptionalVarianceLogBounds

/-! # The explicit exceptional-row rescaling shrinks each exceptional row mass -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem background_exceptional_row_decomposition (S : Profile ι) (E : Finset (ι × ι)) (i : ι) :
    rowVarianceSum S i = rowVarianceSum (backgroundProfile S E) i + exceptionalRowMass S E i := by
  unfold rowVarianceSum exceptionalRowMass backgroundProfile
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem exceptional_row_rescale_apply {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (E : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ) (i j : ι) :
    rescaleProfile S (exceptionalRowReduction S E δ) (fun _ => 0) i j =
      S i j / (1 + exceptionalRowMass S E i / δ) := by
  have hp : 0 < 1 + exceptionalRowMass S E i / δ := by
    linarith [div_nonneg (exceptionalRowMass_nonneg hS E i) hδ.le]
  simp only [rescaleProfile, exceptionalRowReduction, add_zero, Real.exp_neg]
  rw [Real.exp_log hp]
  exact mul_comm _ _

theorem exceptional_row_mass_div_le {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 < δ) :
    e / (1 + e / δ) ≤ δ := by
  have hp : 0 < 1 + e / δ := by positivity
  apply (div_le_iff₀ hp).mpr
  have h : δ * (1 + e / δ) = δ + e := by field_simp <;> ring
  rw [h]
  linarith

theorem exceptional_rescaled_entry_le {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (E : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ) (i j : ι) :
    rescaleProfile S (exceptionalRowReduction S E δ) (fun _ => 0) i j ≤ backgroundProfile S E i j + δ := by
  rw [exceptional_row_rescale_apply hS E hδ]
  have he := exceptionalRowMass_nonneg hS E i
  have hp : 0 < 1 + exceptionalRowMass S E i / δ := by positivity
  by_cases hij : (i,j) ∈ E
  · have hs : S i j ≤ exceptionalRowMass S E i := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => if (i,j) ∈ E then S i j else 0)
        (fun j _ => by split_ifs <;> simp_all) (Finset.mem_univ j)
      simpa only [if_pos hij, exceptionalRowMass] using h
    rw [backgroundProfile, if_pos hij, zero_add]
    exact (div_le_div_of_nonneg_right hs hp.le).trans (exceptional_row_mass_div_le he hδ)
  · rw [backgroundProfile, if_neg hij]
    have hle : S i j / (1 + exceptionalRowMass S E i / δ) ≤ S i j :=
      (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg (hS i j) (div_nonneg he hδ.le)])
    linarith

theorem exceptional_rescaled_row_le {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (E : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    rowVarianceSum (rescaleProfile S (exceptionalRowReduction S E δ) (fun _ => 0)) i ≤
      rowVarianceSum (backgroundProfile S E) i + δ := by
  have he := exceptionalRowMass_nonneg hS E i
  have hb := rowVarianceSum_nonneg (backgroundProfile S E) (backgroundProfile_nonneg hS E) i
  have hp : 0 < 1 + exceptionalRowMass S E i / δ := by positivity
  have hRow : rowVarianceSum (rescaleProfile S (exceptionalRowReduction S E δ) (fun _ => 0)) i =
      rowVarianceSum S i / (1 + exceptionalRowMass S E i / δ) := by
    unfold rowVarianceSum
    simp_rw [exceptional_row_rescale_apply hS E hδ]
    rw [Finset.sum_div]
  rw [hRow, background_exceptional_row_decomposition S E i, add_div]
  have hle : rowVarianceSum (backgroundProfile S E) i / (1 + exceptionalRowMass S E i / δ) ≤
      rowVarianceSum (backgroundProfile S E) i := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hb (div_nonneg he hδ.le)]
  exact add_le_add hle (exceptional_row_mass_div_le he hδ)

theorem averageLogRows_le_of_row_le_add [Nonempty ι] (S T : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hT : ∀ i j, 0 ≤ T i j) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRows : ∀ i, rowVarianceSum S i ≤ rowVarianceSum T i + δ) {r : ℝ} (hr : 0 < r) :
    averageLogRows S r ≤ averageLogRows T r + δ / r ^ 2 := by
  have hrow (i : ι) : Real.log (1 + rowVarianceSum S i / r ^ 2) ≤
      Real.log (1 + rowVarianceSum T i / r ^ 2) + δ / r ^ 2 := by
    have h := Real.log_le_log (show 0 < 1 + rowVarianceSum S i / r ^ 2 by
      have hnon := rowVarianceSum_nonneg S hS i
      positivity)
      (add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right (hRows i) (sq_nonneg r)))
    rw [add_div] at h
    have hs := log_one_add_add_le (div_nonneg (rowVarianceSum_nonneg T hT i) (sq_nonneg r))
      (div_nonneg hδ (sq_nonneg r))
    have hd := Real.log_le_sub_one_of_pos (show 0 < 1 + δ / r ^ 2 by positivity)
    linarith
  have h := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)) (Nat.cast_nonneg (Fintype.card ι))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div] at h
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hN] at h
  exact h

end EllipticLaw.Section4
