module

public import EllipticLaw.Section4.FockBrownRadial
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The finite labelled tree statistics in Corollaries 5.1 and 5.2

The sum is over all maps from vertices to matrix indices, including maps with
repeated labels. The definition applies to any finite graph; the convergence
criteria restrict it to trees.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

def treeEdgeLabelWeight (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (φ : V → ι) : Sym2 V → ℝ := Sym2.lift ⟨fun v w => S (φ v) (φ w), fun v w => hSym _ _⟩

theorem treeEdgeLabelWeight_mk (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (φ : V → ι) (v w : V) : treeEdgeLabelWeight S hSym φ s(v, w) = S (φ v) (φ w) := rfl

def treeWeight (T : SimpleGraph V) (S : Profile ι) (hSym : ∀ i j, S i j = S j i) : ℝ := by
  classical
  exact (∑ φ : V → ι, ∏ e ∈ T.edgeFinset, treeEdgeLabelWeight S hSym φ e) / Fintype.card ι

def markedTreeWeight (T : SimpleGraph V) (S : Profile ι) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (k ℓ : V → ℕ) : ℂ := by
  classical
  exact (∑ φ : V → ι, (∏ e ∈ T.edgeFinset, (treeEdgeLabelWeight S hSym φ e : ℂ)) *
    ∏ v, (a (φ v)) ^ k v * (star (a (φ v))) ^ ℓ v) / Fintype.card ι

theorem treeWeight_nonneg (T : SimpleGraph V) (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i) : 0 ≤ treeWeight T S hSym := by
  classical
  unfold treeWeight
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro φ _
  apply Finset.prod_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | _ v w => exact hS _ _

theorem markedTreeWeight_zero_marks (T : SimpleGraph V) (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) :
    markedTreeWeight T S hSym a (fun _ => 0) (fun _ => 0) = (treeWeight T S hSym : ℂ) := by
  classical
  simp only [markedTreeWeight, pow_zero, mul_one, Finset.prod_const_one,
    treeWeight, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_natCast]

theorem markedTreeWeight_zero_field (T : SimpleGraph V) (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) (k ℓ : V → ℕ)
    (hMark : ∃ v, k v ≠ 0 ∨ ℓ v ≠ 0) :
    markedTreeWeight T S hSym (fun _ => 0) k ℓ = 0 := by
  classical
  obtain ⟨v, hv⟩ := hMark
  have hz : (∏ w : V, (0 : ℂ) ^ k w * (star (0 : ℂ)) ^ ℓ w) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rcases hv with hk | hℓ
    · simp only [zero_pow hk, zero_mul]
    · simp only [star_zero, zero_pow hℓ, mul_zero]
  unfold markedTreeWeight
  simp only [hz, mul_zero, Finset.sum_const_zero, zero_div]

end EllipticLaw.Section5
