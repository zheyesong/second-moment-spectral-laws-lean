module

public import EllipticLaw.Section4.RevealHistories

/-! # Joint sampling, actual posteriors and likelihoods of reveal histories -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

theorem revealStepAverage_mass (P : FiniteLaw α) (bits : ι → α → Bool) (a : α) :
    revealStepAverage P bits (fun Q => Q.mass a) = P.mass a := by
  rw [revealStepAverage_eq]
  have hh (i : ι) : (∑ b, (P.map (bits i)).mass b * (P.condition (bits i) b).mass a) = P.mass a := by
    simp only [FiniteLaw.condition_mass_recover, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

theorem revealHistoryAverage_mass (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) (a : α) :
    revealHistoryAverage P bits n (fun Q => Q.mass a) = P.mass a := by
  induction n generalizing P with
  | zero => exact revealHistoryAverage_zero P bits _
  | succ n ih =>
      rw [revealHistoryAverage_succ]
      simp_rw [ih]
      exact revealStepAverage_mass P bits a

def revealHistoryJoint (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) :
    FiniteLaw (RevealHistory ι n × α) :=
  (revealHistoryLaw P bits n).compProd (revealHistoryPosterior P bits n)

theorem revealHistoryJoint_original_marginal [DecidableEq α]
    (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) :
    (revealHistoryJoint P bits n).map Prod.snd = P := by
  rw [revealHistoryJoint, FiniteLaw.compProd_map_snd]
  apply FiniteLaw.ext_mass
  funext a
  exact revealHistoryAverage_mass P bits n a

theorem revealHistoryJoint_record_marginal [DecidableEq ι]
    (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) :
    (revealHistoryJoint P bits n).map Prod.fst = revealHistoryLaw P bits n :=
  FiniteLaw.compProd_map_fst _ _

theorem revealHistoryJoint_actual_posterior [DecidableEq α] [DecidableEq ι]
    (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) (h : RevealHistory ι n)
    (hh : 0 < (revealHistoryLaw P bits n).mass h) :
    ((revealHistoryJoint P bits n).condition Prod.fst h).map Prod.snd =
      revealHistoryPosterior P bits n h :=
  FiniteLaw.compProd_condition_fst_map_snd _ _ h hh

def revealHistoryConsistent (bits : ι → α → Bool) (a : α) :
    (n : ℕ) → RevealHistory ι n → Prop
  | 0, _ => True
  | n + 1, h => bits h.1.1 a = h.1.2 ∧ revealHistoryConsistent bits a n h.2

instance revealHistoryConsistentDecidable (bits : ι → α → Bool) (a : α)
    (n : ℕ) (h : RevealHistory ι n) : Decidable (revealHistoryConsistent bits a n h) :=
  Classical.propDecidable _

theorem revealHistory_likelihood [DecidableEq ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (n : ℕ) (h : RevealHistory ι n) (a : α) :
    (revealHistoryLaw P bits n).mass h * (revealHistoryPosterior P bits n h).mass a =
      (if revealHistoryConsistent bits a n h then
        (Fintype.card ι : ℝ)⁻¹ ^ n * P.mass a else 0) := by
  classical
  induction n generalizing P with
  | zero =>
      cases h
      simp [revealHistoryLaw, revealHistoryPosterior, revealHistoryConsistent, FiniteLaw.dirac]
  | succ n ih =>
      rcases h with ⟨⟨i, b⟩, h⟩
      change ((Fintype.card ι : ℝ)⁻¹ * (P.map (bits i)).mass b *
          (revealHistoryLaw (P.condition (bits i) b) bits n).mass h) *
        (revealHistoryPosterior (P.condition (bits i) b) bits n h).mass a = _
      rw [mul_assoc, ih]
      by_cases hc : revealHistoryConsistent bits a n h
      · simp only [hc, if_true, revealHistoryConsistent, and_true]
        have he : (Fintype.card ι : ℝ)⁻¹ * (P.map (bits i)).mass b *
            ((Fintype.card ι : ℝ)⁻¹ ^ n * (P.condition (bits i) b).mass a) =
              (Fintype.card ι : ℝ)⁻¹ ^ (n + 1) *
                ((P.map (bits i)).mass b * (P.condition (bits i) b).mass a) := by ring
        rw [he, FiniteLaw.condition_mass_recover]
        by_cases hb : bits i a = b <;> simp only [hb, if_true, if_false, mul_zero]
      · simp only [hc, if_false, revealHistoryConsistent, and_false, mul_zero]

end EllipticLaw.Section4
