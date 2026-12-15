module

public import EllipticLaw.Section4.UniformRevealStep

/-! # Finite histories of independent uniform indicator reveals

Each node chooses an index uniformly, observes its actual indicator, and
uses the corresponding actual conditional law for the rest of the history.
Null histories carry zero weight.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

universe u

def RevealHistory (ι : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => (ι × Bool) × RevealHistory ι n

instance revealHistoryFintype (ι : Type u) [Fintype ι] (n : ℕ) : Fintype (RevealHistory ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype ((ι × Bool) × RevealHistory ι n))

instance revealHistoryDecidableEq (ι : Type u) [DecidableEq ι] (n : ℕ) :
    DecidableEq (RevealHistory ι n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih => exact inferInstanceAs (DecidableEq ((ι × Bool) × RevealHistory ι n))

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

def revealHistoryLaw (P : FiniteLaw α) (bits : ι → α → Bool) :
    (n : ℕ) → FiniteLaw (RevealHistory ι n)
  | 0 => FiniteLaw.dirac (α := PUnit) PUnit.unit
  | n + 1 => (revealStepLaw P bits).compProd
      (fun ib => revealHistoryLaw (P.condition (bits ib.1) ib.2) bits n)

def revealHistoryPosterior (P : FiniteLaw α) (bits : ι → α → Bool) :
    (n : ℕ) → RevealHistory ι n → FiniteLaw α
  | 0, _ => P
  | n + 1, h => revealHistoryPosterior (P.condition (bits h.1.1) h.1.2) bits n h.2

def revealHistoryAverage (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F : FiniteLaw α → ℝ) : ℝ :=
  ∑ h, (revealHistoryLaw P bits n).mass h * F (revealHistoryPosterior P bits n h)

theorem revealHistoryAverage_zero (P : FiniteLaw α) (bits : ι → α → Bool)
    (F : FiniteLaw α → ℝ) : revealHistoryAverage P bits 0 F = F P := by
  simp [revealHistoryAverage, revealHistoryLaw, revealHistoryPosterior, FiniteLaw.dirac, RevealHistory]

theorem revealHistoryAverage_succ (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F : FiniteLaw α → ℝ) :
    revealHistoryAverage P bits (n + 1) F =
      revealStepAverage P bits (fun Q => revealHistoryAverage Q bits n F) := by
  change (∑ h : (ι × Bool) × RevealHistory ι n,
      (revealStepLaw P bits).mass h.1 *
        (revealHistoryLaw (P.condition (bits h.1.1) h.1.2) bits n).mass h.2 *
        F (revealHistoryPosterior (P.condition (bits h.1.1) h.1.2) bits n h.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [revealStepAverage, revealHistoryAverage, Finset.mul_sum, mul_assoc]

theorem revealHistoryAverage_const (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) (c : ℝ) :
    revealHistoryAverage P bits n (fun _ => c) = c := by
  unfold revealHistoryAverage
  rw [← Finset.sum_mul, (revealHistoryLaw P bits n).total, one_mul]

theorem revealHistoryAverage_nonneg (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F : FiniteLaw α → ℝ) (hF : ∀ Q, 0 ≤ F Q) : 0 ≤ revealHistoryAverage P bits n F :=
  Finset.sum_nonneg (fun h _ => mul_nonneg ((revealHistoryLaw P bits n).nonneg h) (hF _))

theorem revealHistoryAverage_mono (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F G : FiniteLaw α → ℝ) (hFG : ∀ Q, F Q ≤ G Q) :
    revealHistoryAverage P bits n F ≤ revealHistoryAverage P bits n G :=
  Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hFG _) ((revealHistoryLaw P bits n).nonneg h))

theorem revealHistoryAverage_sub (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F G : FiniteLaw α → ℝ) :
    revealHistoryAverage P bits n (fun Q => F Q - G Q) =
      revealHistoryAverage P bits n F - revealHistoryAverage P bits n G := by
  simp only [revealHistoryAverage, mul_sub, Finset.sum_sub_distrib]

theorem revealHistoryAverage_mul (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F : FiniteLaw α → ℝ) (c : ℝ) :
    revealHistoryAverage P bits n (fun Q => c * F Q) = c * revealHistoryAverage P bits n F := by
  simp only [revealHistoryAverage, Finset.mul_sum, mul_left_comm]

theorem revealHistoryAverage_succ_right (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ)
    (F : FiniteLaw α → ℝ) :
    revealHistoryAverage P bits (n + 1) F =
      revealHistoryAverage P bits n (fun Q => revealStepAverage Q bits F) := by
  induction n generalizing P with
  | zero => simp only [revealHistoryAverage_succ, revealHistoryAverage_zero]
  | succ n ih =>
      rw [revealHistoryAverage_succ]
      simp_rw [ih]
      exact (revealHistoryAverage_succ P bits n (fun Q => revealStepAverage Q bits F)).symm

theorem revealHistory_entropy_drop (P : FiniteLaw α) (bits : ι → α → Bool) (n : ℕ) :
    revealHistoryAverage P bits n (fun Q => coordinateEntropySum Q bits) -
      revealHistoryAverage P bits (n + 1) (fun Q => coordinateEntropySum Q bits) =
      (Fintype.card ι : ℝ)⁻¹ * revealHistoryAverage P bits n (fun Q => coordinateInformationSum Q bits) := by
  rw [revealHistoryAverage_succ_right, ← revealHistoryAverage_sub]
  simp_rw [revealStep_entropy_drop]
  rw [revealHistoryAverage_mul]

end EllipticLaw.Section4
