module

public import EllipticLaw.Appendix.PairCoefficientLp

/-! # Appendix A.3: Euclidean coefficient energy and the canonical product norm -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {d : ℕ}

/-- Squared Euclidean norm of a linear coefficient vector and one quadratic coefficient. -/
def localCoefficientEnergy (a : (Fin d → ℂ) × ℂ) : ℝ :=
  (∑ i, ‖a.1 i‖ ^ 2) + ‖a.2‖ ^ 2

theorem localCoefficientEnergy_nonneg (a : (Fin d → ℂ) × ℂ) :
    0 ≤ localCoefficientEnergy a := by
  unfold localCoefficientEnergy
  positivity

theorem localCoefficientEnergy_le_norm_sq (a : (Fin d → ℂ) × ℂ) :
    localCoefficientEnergy a ≤ (d + 1 : ℝ) * ‖a‖ ^ 2 := by
  have hcoord : ∀ i, ‖a.1 i‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    intro i
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm a.1 i).trans (norm_fst_le a)) 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hb : ‖a.2‖ ^ 2 ≤ ‖a‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le a) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold localCoefficientEnergy
  nlinarith

theorem norm_sq_le_localCoefficientEnergy (a : (Fin d → ℂ) × ℂ) :
    ‖a‖ ^ 2 ≤ localCoefficientEnergy a := by
  have he := localCoefficientEnergy_nonneg a
  have hroot : Real.sqrt (localCoefficientEnergy a) ^ 2 = localCoefficientEnergy a :=
    Real.sq_sqrt he
  have hcoord : ∀ i, ‖a.1 i‖ ≤ Real.sqrt (localCoefficientEnergy a) := by
    intro i
    have hi : ‖a.1 i‖ ^ 2 ≤ ∑ j, ‖a.1 j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖a.1 j‖) (Finset.mem_univ i)
    have hb := sq_nonneg ‖a.2‖
    have hr := Real.sqrt_nonneg (localCoefficientEnergy a)
    have hei : ‖a.1 i‖ ^ 2 ≤ localCoefficientEnergy a := by
      unfold localCoefficientEnergy
      linarith
    nlinarith [norm_nonneg (a.1 i)]
  have hlin : ‖a.1‖ ≤ Real.sqrt (localCoefficientEnergy a) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hcoord
  have hb : ‖a.2‖ ≤ Real.sqrt (localCoefficientEnergy a) := by
    have hsum : 0 ≤ ∑ j, ‖a.1 j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have heb : ‖a.2‖ ^ 2 ≤ localCoefficientEnergy a := by
      unfold localCoefficientEnergy
      linarith
    nlinarith [norm_nonneg a.2, Real.sqrt_nonneg (localCoefficientEnergy a)]
  have hn : ‖a‖ ≤ Real.sqrt (localCoefficientEnergy a) := by
    rw [Prod.norm_def]
    exact max_le hlin hb
  nlinarith [norm_nonneg a, Real.sqrt_nonneg (localCoefficientEnergy a)]

end EllipticLaw
