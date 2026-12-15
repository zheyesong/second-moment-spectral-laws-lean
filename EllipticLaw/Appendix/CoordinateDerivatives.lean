module

public import EllipticLaw.Appendix.CubeProductMeasure

/-! # Coordinate derivatives and energy under the head--tail decomposition of a cube -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem finCons_continuous {α : Type*} [TopologicalSpace α] (n : ℕ) :
    Continuous (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using continuous_fst
  · simpa only [Fin.cons_succ, Function.comp_def] using! (continuous_apply j).comp continuous_snd

def HasCoordinateDerivatives {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : Fin n → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x i, HasDerivAt (fun t => f (Function.update x i t)) (g i x) (x i)

theorem HasCoordinateDerivatives.head {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (h : HasCoordinateDerivatives f g)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (Fin.cons u x)) (g 0 (Fin.cons t x)) t := by
  simpa only [Fin.update_cons_zero, Fin.cons_zero] using h (Fin.cons t x) 0

theorem HasCoordinateDerivatives.tail {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (h : HasCoordinateDerivatives f g) (t : ℝ) :
    HasCoordinateDerivatives (fun x => f (Fin.cons t x)) (fun i x => g i.succ (Fin.cons t x)) := by
  intro x i
  simpa only [← Fin.cons_update, Fin.cons_succ] using h (Fin.cons t x) i.succ

def coordinateDerivativeEnergy {n : ℕ} (g : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, g i x ^ 2

theorem coordinateDerivativeEnergy_nonneg {n : ℕ} (g : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ coordinateDerivativeEnergy g x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coordinateDerivativeEnergy_continuous {n : ℕ} {g : Fin n → (Fin n → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i)) : Continuous (coordinateDerivativeEnergy g) := by
  unfold coordinateDerivativeEnergy
  fun_prop

theorem coordinateDerivativeEnergy_cons {n : ℕ} (g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    coordinateDerivativeEnergy g (Fin.cons t x) = g 0 (Fin.cons t x) ^ 2 +
      coordinateDerivativeEnergy (fun i y => g i.succ (Fin.cons t y)) x := by
  simp only [coordinateDerivativeEnergy, Fin.sum_univ_succ]

end EllipticLaw
