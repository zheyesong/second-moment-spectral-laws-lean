module

public import EllipticLaw.Appendix.GoodSubsetProbability
public import EllipticLaw.Appendix.SubsetEntropy

/-! # Appendix A.2: an exponentially large family of good subsets -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

def goodChoices (S : Profile ι) (p : unitInterval) (δ β : ℝ) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter (fun ω => ω ∈ goodSample S p δ β)

def goodSubsetFamily (S : Profile ι) (p : unitInterval) (δ β : ℝ) : Finset (Finset ι) :=
  (goodChoices S p δ β).image subsetChoiceEquiv

omit [Nonempty ι] in
theorem coe_goodChoices (S : Profile ι) (p : unitInterval) (δ β : ℝ) :
    (goodChoices S p δ β : Set (ι → Bool)) = goodSample S p δ β := by
  classical
  ext ω
  simp [goodChoices]

omit [Nonempty ι] in
theorem goodSubsetFamily_card (S : Profile ι) (p : unitInterval) (δ β : ℝ) :
    (goodSubsetFamily S p δ β).card = (goodChoices S p δ β).card :=
  Finset.card_image_of_injective _ subsetChoiceEquiv.injective

omit [Nonempty ι] in
theorem goodChoices_mass (S : Profile ι) (p : unitInterval) (δ β : ℝ) :
    (∑ ω ∈ goodChoices S p δ β, (subsetSamplingMeasure p).real {ω}) =
      (subsetSamplingMeasure p).real (goodSample S p δ β) := by
  rw [sum_measureReal_singleton, coe_goodChoices]

theorem goodChoices_mass_le_count (S : Profile ι) (p : unitInterval)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (δ β : ℝ) :
    (subsetSamplingMeasure p).real (goodSample S p δ β) ≤
      ((goodChoices S p δ β).card : ℝ) *
        Real.exp (-(Fintype.card ι : ℝ) * binaryEntropy p +
          (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)|) := by
  classical
  rw [← goodChoices_mass]
  calc
    _ ≤ ∑ _ω ∈ goodChoices S p δ β,
        Real.exp (-(Fintype.card ι : ℝ) * binaryEntropy p +
          (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)|) := by
      apply Finset.sum_le_sum
      intro ω hω
      exact subsetSampling_atom_upper p hp₀ hp₁ ω
        ((Finset.mem_filter.mp hω).2.2.le)
    _ = _ := by simp

/-- A finite entropy lower bound, valid as soon as the good event has mass at least one half. -/
theorem goodSubsetFamily_log_count_lower (S : Profile ι) (p : unitInterval)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (δ β : ℝ)
    (hmass : (1 : ℝ) / 2 ≤ (subsetSamplingMeasure p).real (goodSample S p δ β)) :
    binaryEntropy p - δ * |Real.log p - Real.log (1 - p)| -
        Real.log 2 / Fintype.card ι ≤
      Real.log ((goodSubsetFamily S p δ β).card : ℝ) / Fintype.card ι := by
  have hb := hmass.trans (goodChoices_mass_le_count S p hp₀ hp₁ δ β)
  have hpos : (0 : ℝ) < (goodChoices S p δ β).card := by
    have he := Real.exp_pos (-(Fintype.card ι : ℝ) * binaryEntropy p +
      (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)|)
    nlinarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hb
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one] at hlog
  rw [goodSubsetFamily_card]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hn).mpr
  have halg : (binaryEntropy (p : ℝ) - δ * |Real.log p - Real.log (1 - p)| -
      Real.log 2 / Fintype.card ι) * (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) * binaryEntropy p -
        (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)| - Real.log 2 := by
    field_simp
  rw [halg]
  linarith

end EllipticLaw
