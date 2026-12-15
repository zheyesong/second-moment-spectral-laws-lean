module

public import EllipticLaw.Appendix.SmallBallNegativeMoments

/-! # Appendix A.3: negative-power Jensen bounds for normalized rows -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem convexOn_rpow_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ p) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx)))
  · intro x hx
    exact (Real.differentiableAt_rpow_const_of_ne p (ne_of_gt (by simpa using hx))).differentiableWithinAt
  simp only [interior_Ioi]
  intro x hx y hy hxy
  simp only [id_eq, Real.deriv_rpow_const]
  exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hp

theorem weighted_norm_negativePower_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i, w i * ‖z i‖ ^ 2) ^ (-b / 2) ≤ ∑ i, w i * ‖z i‖ ^ (-b) := by
  have hJ := (convexOn_rpow_nonpos (p := -b / 2) (by linarith)).map_sum_le
    (t := Finset.univ) (w := w) (p := fun i => ‖z i‖ ^ 2)
    (fun i _ => hw i) hw1 (fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (hz i)))
  simp only [smul_eq_mul] at hJ
  convert hJ using 1
  congr 1
  funext i
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  ring

theorem weighted_norm_negativeMoment_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f : ι → Ω → ℂ) (hf : ∀ i, Measurable (f i)) (hnz : ∀ i, ∀ᵐ x ∂μ, f i x ≠ 0)
    {b K : ℝ} (hb : 0 ≤ b) (hi : ∀ i, Integrable (fun x => ‖f i x‖ ^ (-b)) μ)
    (hbound : ∀ i, (∫ x, ‖f i x‖ ^ (-b) ∂μ) ≤ K) :
    Integrable (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) μ ∧
      (∫ x, (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2) ∂μ) ≤ K := by
  have hs : Integrable (fun x => ∑ i, w i * ‖f i x‖ ^ (-b)) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).const_mul (w i))
  have hm : Measurable (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) := by fun_prop
  have hle : ∀ᵐ x ∂μ, (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2) ≤
      ∑ i, w i * ‖f i x‖ ^ (-b) := by
    filter_upwards [ae_all_iff.mpr hnz] with x hx
    exact weighted_norm_negativePower_le w hw hw1 (fun i => f i x) hx hb
  have hint : Integrable (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) μ :=
    hs.mono_nonneg hm.aestronglyMeasurable
      (ae_of_all μ (fun x => Real.rpow_nonneg
        (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))) _)) hle
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x, ∑ i, w i * ‖f i x‖ ^ (-b) ∂μ := integral_mono_ae hint hs hle
    _ = ∑ i, w i * ∫ x, ‖f i x‖ ^ (-b) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
      simp only [integral_const_mul]
    _ ≤ ∑ i, w i * K := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hw i))
    _ = K := by rw [← Finset.sum_mul, hw1, one_mul]

theorem weighted_norm_negativeMoment_bound_on_support {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (f : ι → Ω → ℂ) (hf : ∀ i, Measurable (f i))
    (hnz : ∀ i, w i ≠ 0 → ∀ᵐ x ∂μ, f i x ≠ 0)
    {b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K)
    (hi : ∀ i, w i ≠ 0 → Integrable (fun x => ‖f i x‖ ^ (-b)) μ)
    (hbound : ∀ i, w i ≠ 0 → (∫ x, ‖f i x‖ ^ (-b) ∂μ) ≤ K) :
    Integrable (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) μ ∧
      (∫ x, (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2) ∂μ) ≤ K := by
  classical
  let g : ι → Ω → ℂ := fun i => if w i = 0 then fun _ => 1 else f i
  have hg : ∀ i, Measurable (g i) := by
    intro i
    dsimp only [g]
    split_ifs
    · exact measurable_const
    · exact hf i
  have hgnz : ∀ i, ∀ᵐ x ∂μ, g i x ≠ 0 := by
    intro i
    dsimp only [g]
    split_ifs with hh
    · exact ae_of_all μ (fun _ => one_ne_zero)
    · exact hnz i hh
  have hgi : ∀ i, Integrable (fun x => ‖g i x‖ ^ (-b)) μ := by
    intro i
    dsimp only [g]
    split_ifs with hh
    · simp
    · exact hi i hh
  have hgb : ∀ i, (∫ x, ‖g i x‖ ^ (-b) ∂μ) ≤ K := by
    intro i
    dsimp only [g]
    split_ifs with hh
    · simpa using hK
    · exact hbound i hh
  have he : (fun x => (∑ i, w i * ‖f i x‖ ^ 2) ^ (-b / 2)) =
      (fun x => (∑ i, w i * ‖g i x‖ ^ 2) ^ (-b / 2)) := by
    funext x
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : w i = 0 <;> simp [g, hh]
  rw [he]
  exact weighted_norm_negativeMoment_bound μ w hw hw1 g hg hgnz hb hgi hgb

end EllipticLaw
