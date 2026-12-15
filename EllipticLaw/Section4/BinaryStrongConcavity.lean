module

public import EllipticLaw.Section4.FiniteBinaryEntropy
public import Mathlib.Analysis.Convex.Deriv

/-! # A quantitative concavity bound for binary entropy

The correction `H(p) + 2 p^2` is concave on the closed unit interval.
This gives the exact constant needed for the binary covariance information bound.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def adjustedBinaryEntropy (p : ℝ) : ℝ := Real.binEntropy p + 2 * p ^ 2

theorem adjustedBinaryEntropy_hasDerivAt {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt adjustedBinaryEntropy (Real.log (1 - p) - Real.log p + 4 * p) p := by
  have hh := (Real.hasDerivAt_binEntropy hp.ne' (ne_of_lt hp1)).add
    (((hasDerivAt_id p).pow 2).const_mul 2)
  convert hh using 1
  · rfl
  · dsimp
    ring

theorem adjustedBinaryEntropy_derivative_hasDerivAt {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x => Real.log (1 - x) - Real.log x + 4 * x)
      (4 - 1 / p - 1 / (1 - p)) p := by
  have hh := ((((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).log
    (sub_pos.mpr hp1).ne').sub ((hasDerivAt_id p).log hp.ne')).add ((hasDerivAt_id p).const_mul 4)
  convert hh using 1
  · rfl
  · dsimp
    ring

theorem adjustedBinaryEntropy_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) adjustedBinaryEntropy := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun p => Real.log (1 - p) - Real.log p + 4 * p)
    (f'' := fun p => 4 - 1 / p - 1 / (1 - p)) (convex_Icc 0 1)
    (by unfold adjustedBinaryEntropy; fun_prop) ?_ ?_ ?_
  · intro p hp
    simp only [interior_Icc, mem_Ioo] at hp
    exact (adjustedBinaryEntropy_hasDerivAt hp.1 hp.2).hasDerivWithinAt
  · intro p hp
    simp only [interior_Icc, mem_Ioo] at hp
    exact (adjustedBinaryEntropy_derivative_hasDerivAt hp.1 hp.2).hasDerivWithinAt
  · intro p hp
    simp only [interior_Icc, mem_Ioo] at hp
    have h1 : 0 < 1 - p := sub_pos.mpr hp.2
    have he : 4 - 1 / p - 1 / (1 - p) =
        (4 * p * (1 - p) - 1) / (p * (1 - p)) := by
      field_simp [hp.1.ne', h1.ne']
      <;> ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (2 * p - 1)]) (mul_pos hp.1 h1).le

theorem binary_entropy_jensen_gap {p q t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * t * (1 - t) * (p - q) ^ 2 ≤
      Real.binEntropy ((1 - t) * p + t * q) -
        ((1 - t) * Real.binEntropy p + t * Real.binEntropy q) := by
  have hh := adjustedBinaryEntropy_concave.2 hp hq (sub_nonneg.mpr ht.2) ht.1
    (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, adjustedBinaryEntropy] at hh
  have he : (1 - t) * p ^ 2 + t * q ^ 2 - ((1 - t) * p + t * q) ^ 2 =
      t * (1 - t) * (p - q) ^ 2 := by ring
  nlinarith

end EllipticLaw.Section4
