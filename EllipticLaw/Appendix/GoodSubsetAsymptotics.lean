module

public import EllipticLaw.Appendix.GoodSubsetCount
public import EllipticLaw.GaussianReduction

/-! # Appendix A.2: good subsets have asymptotic entropy `H(lambda)` -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def subsetTolerance (ε : ℝ) : ℝ := Real.sqrt (Real.sqrt ε)

theorem subsetTolerance_nonneg (ε : ℝ) : 0 ≤ subsetTolerance ε := Real.sqrt_nonneg _

theorem subsetTolerance_pos {ε : ℝ} (hε : 0 < ε) : 0 < subsetTolerance ε :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε)

theorem subsetTolerance_fourth {ε : ℝ} (hε : 0 ≤ ε) : subsetTolerance ε ^ 4 = ε := by
  unfold subsetTolerance
  calc
    _ = (Real.sqrt (Real.sqrt ε) ^ 2) ^ 2 := by ring
    _ = ε := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hε]

theorem ProfileSequence.epsilon_pos (S : ProfileSequence) (n : ℕ) : 0 < S.epsilon n := by
  have h := one_le_card_mul_entry_bound (S.stochastic n) (S.entry_le n) 0
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  have hn : (0 : ℝ) < n + 1 := by positivity
  nlinarith

theorem goodSample_fourth_root_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : unitInterval) (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 < ε) (hentry : ∀ i j, S i j ≤ ε) :
    1 - subsetTolerance ε - subsetTolerance ε ^ 2 ≤
      (subsetSamplingMeasure p).real (goodSample S p (subsetTolerance ε) (subsetTolerance ε)) := by
  classical
  let δ := subsetTolerance ε
  have hδ : 0 < δ := subsetTolerance_pos hε
  have hδ4 : δ ^ 4 = ε := subsetTolerance_fourth hε.le
  have h := goodSample_probability_lower p S hS hε.le hentry hδ hδ
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hN : 1 ≤ (Fintype.card ι : ℝ) * ε :=
    one_le_card_mul_entry_bound hS hentry (Classical.choice inferInstance)
  have hfirst : ε / (δ ^ 2 * δ) = δ := by
    rw [← hδ4]
    field_simp
  have hsecond : 1 / ((Fintype.card ι : ℝ) * δ ^ 2) ≤ δ ^ 2 := by
    apply (div_le_iff₀ (mul_pos hn (sq_pos_of_pos hδ))).mpr
    nlinarith
  rw [hfirst] at h
  dsimp only [δ] at h hsecond
  linarith

theorem ProfileSequence.subsetTolerance_tendsto (S : ProfileSequence) :
    Tendsto (fun n => subsetTolerance (S.epsilon n)) atTop (nhds 0) := by
  simpa only [subsetTolerance, Real.sqrt_zero] using S.vanishing.sqrt.sqrt

theorem goodSample_probability_tendsto_one (p : unitInterval) (S : ProfileSequence) :
    Tendsto (fun n => (subsetSamplingMeasure (ι := Fin (n + 1)) p).real
      (goodSample (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))))
      atTop (nhds 1) := by
  have hl : Tendsto (fun n => 1 - subsetTolerance (S.epsilon n) - subsetTolerance (S.epsilon n) ^ 2)
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub S.subsetTolerance_tendsto).sub (S.subsetTolerance_tendsto.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    exact goodSample_fourth_root_lower p (S.S n) (S.stochastic n) (S.epsilon_pos n) (S.entry_le n)
  · intro n
    exact measureReal_le_one

theorem goodSubsetFamily_entropy_lower (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (S : ProfileSequence) :
    AsymptoticLower (fun n =>
      Real.log ((goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n))
        (subsetTolerance (S.epsilon n))).card : ℝ) / (n + 1 : ℝ)) (binaryEntropy p) := by
  have hmass : ∀ᶠ n in atTop, (1 : ℝ) / 2 ≤
      (subsetSamplingMeasure (ι := Fin (n + 1)) p).real
        (goodSample (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))) :=
    ((tendsto_order.mp (goodSample_probability_tendsto_one p S)).1 _ (by norm_num)).mono (fun _ h => h.le)
  have herr : Tendsto (fun n => subsetTolerance (S.epsilon n) * |Real.log p - Real.log (1 - p)| +
      Real.log 2 / (n + 1 : ℝ)) atTop (nhds 0) := by
    have hdim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2)
    simpa only [zero_mul, mul_zero, zero_add, mul_one_div] using
      (S.subsetTolerance_tendsto.mul_const |Real.log p - Real.log (1 - p)|).add hdim
  intro η hη
  filter_upwards [hmass, (tendsto_order.mp herr).2 η hη] with n hn he
  have h := goodSubsetFamily_log_count_lower (S.S n) p hp₀ hp₁ _ _ hn
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  linarith

end EllipticLaw
