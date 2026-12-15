module

public import EllipticLaw.Section4.FiniteLawKernels

/-! # Ordered finite observations of row images -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

universe u

def ImageHistory (β : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => β × ImageHistory β n

instance imageHistoryFintype (β : Type u) [Fintype β] (n : ℕ) : Fintype (ImageHistory β n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (β × ImageHistory β n))

instance imageHistoryDecidableEq (β : Type u) [DecidableEq β] (n : ℕ) :
    DecidableEq (ImageHistory β n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih => exact inferInstanceAs (DecidableEq (β × ImageHistory β n))

variable {ι β : Type*}

def orderedImageHistory (f : ι → β) : (L : List ι) → ImageHistory β L.length
  | [] => PUnit.unit
  | i :: L => (f i, orderedImageHistory f L)

theorem orderedImageHistory_eq_iff (L : List ι) (f g : ι → β) :
    orderedImageHistory f L = orderedImageHistory g L ↔ ∀ i ∈ L, f i = g i := by
  induction L with
  | nil => simp [orderedImageHistory]
  | cons i L ih =>
      change (f i, orderedImageHistory f L) = (g i, orderedImageHistory g L) ↔ _
      simp only [Prod.mk.injEq, ih, List.mem_cons, forall_eq_or_imp]

theorem orderedImageHistory_injective (L : List ι) (hL : ∀ i, i ∈ L) :
    Function.Injective (fun f : ι → β => orderedImageHistory f L) := by
  intro f g h
  funext i
  exact (orderedImageHistory_eq_iff L f g).mp h i (hL i)

variable [Fintype β] [DecidableEq β]

def sequentialImageLaw (K : ι → Finset β → FiniteLaw β) :
    (L : List ι) → Finset β → FiniteLaw (ImageHistory β L.length)
  | [], _ => FiniteLaw.dirac (α := PUnit) PUnit.unit
  | i :: L, used => (K i used).compProd (fun b => sequentialImageLaw K L (insert b used))

def sequentialImageCost (K : ι → Finset β → FiniteLaw β) (f : ι → β) :
    List ι → Finset β → ℝ
  | [], _ => 0
  | i :: L, used => -Real.log ((K i used).mass (f i)) + sequentialImageCost K f L (insert (f i) used)

theorem sequentialImageCost_eq_neg_log (K : ι → Finset β → FiniteLaw β) (f : ι → β)
    (L : List ι) (used : Finset β)
    (h : 0 < (sequentialImageLaw K L used).mass (orderedImageHistory f L)) :
    sequentialImageCost K f L used = -Real.log ((sequentialImageLaw K L used).mass (orderedImageHistory f L)) := by
  induction L generalizing used with
  | nil => simp [sequentialImageCost, sequentialImageLaw, orderedImageHistory, FiniteLaw.dirac]
  | cons i L ih =>
      change 0 < (K i used).mass (f i) *
        (sequentialImageLaw K L (insert (f i) used)).mass (orderedImageHistory f L) at h
      have ha : (K i used).mass (f i) ≠ 0 := by
        intro ha
        rw [ha, zero_mul] at h
        linarith
      have hb : (sequentialImageLaw K L (insert (f i) used)).mass (orderedImageHistory f L) ≠ 0 := by
        intro hb
        rw [hb, mul_zero] at h
        linarith
      have hb' := lt_of_le_of_ne ((sequentialImageLaw K L (insert (f i) used)).nonneg _) (Ne.symm hb)
      change -Real.log ((K i used).mass (f i)) + sequentialImageCost K f L (insert (f i) used) =
        -Real.log ((K i used).mass (f i) *
          (sequentialImageLaw K L (insert (f i) used)).mass (orderedImageHistory f L))
      rw [ih _ hb', Real.log_mul ha hb]
      ring

end EllipticLaw.Section4
