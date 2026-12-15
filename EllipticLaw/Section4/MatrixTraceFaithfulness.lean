module

public import EllipticLaw.Section4.MatrixTracialState

/-! # Faithfulness of a normalized finite matrix trace -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem matrixTraceState_faithful (τ : A →L[ℂ] ℂ)
    (hPos : ∀ a : A, 0 ≤ (τ (star a * a)).re)
    (hFaithful : ∀ a : A, (τ (star a * a)).re = 0 → a = 0)
    (X : CStarMatrix ι ι A) (hX : matrixTraceState τ (star X * X) = 0) : X = 0 := by
  have hr := congrArg Complex.re hX
  rw [matrixTraceState_apply] at hr
  have hN : (Fintype.card ι : ℂ)⁻¹ = Complex.ofReal ((Fintype.card ι : ℝ)⁻¹) := by simp
  rw [hN] at hr
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
  have hSum : (∑ i : ι, ∑ j : ι, (τ (star (X j i) * X j i)).re) = 0 := by
    have hNonzero : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (mul_eq_zero.mp hr).resolve_left hNonzero
  have hRows (i : ι) : (∑ j : ι, (τ (star (X j i) * X j i)).re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hPos (X j i)))).mp hSum i (Finset.mem_univ i)
  apply CStarMatrix.ext
  intro i j
  apply hFaithful (X i j)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hPos (X i j))).mp (hRows j) i (Finset.mem_univ i)

end EllipticLaw.Section4
