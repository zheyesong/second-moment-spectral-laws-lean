module

public import EllipticLaw.Section5.RegularizedSquaredModulusMoments

/-! # Finite tree-coefficient agreement passes to actual word and squared-modulus moments -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable (S T : GeneralProfileSequence)
  (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
  (a : (n : ℕ) → Fin (n + 1) → ℂ)
  (hTree : ∀ t : MarkedPlaneTree, Tendsto (fun n => markedPlaneWeight t (S.S n) (a n) -
    markedPlaneWeight t (T.S n) (a n)) atTop (nhds 0))

include hTree

theorem finite_plane_sum_difference_of_tree_errors (ts : List MarkedPlaneTree) :
    Tendsto (fun n => (ts.map (fun t => markedPlaneWeight t (S.S n) (a n))).sum -
      (ts.map (fun t => markedPlaneWeight t (T.S n) (a n))).sum) atTop (nhds 0) := by
  induction ts with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  | cons t ts ih =>
    have h := (hTree t).add ih
    simp only [add_zero] at h
    convert h using 1
    funext n
    simp only [List.map_cons, List.sum_cons]
    ring

include hSymS hSymT

theorem profile_word_trace_difference_of_tree_errors (W : List ProfileStarLetter) :
    Tendsto (fun n => fockNormalizedMatrixTrace (profileCStarWord (S.S n) (a n) W) -
      fockNormalizedMatrixTrace (profileCStarWord (T.S n) (a n) W)) atTop (nhds 0) := by
  simp_rw [profileCStarWord_trace_eq_treeValue _ (S.nonneg _) (hSymS _),
    profileCStarWord_trace_eq_treeValue _ (T.nonneg _) (hSymT _)]
  exact finite_plane_sum_difference_of_tree_errors S T a hTree (profileWordTreeExpansion W)

theorem profile_polynomial_trace_difference_of_tree_errors (P : ProfileWordPolynomial) :
    Tendsto (fun n => fockNormalizedMatrixTrace (profileWordPolynomialEval (S.S n) (a n) P) -
      fockNormalizedMatrixTrace (profileWordPolynomialEval (T.S n) (a n) P)) atTop (nhds 0) := by
  induction P with
  | nil => simpa [profileWordPolynomialEval] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  | cons p P ih =>
    have hp := (profile_word_trace_difference_of_tree_errors S T hSymS hSymT a hTree p.2).const_mul p.1
    have h := hp.add ih
    simp only [mul_zero, add_zero] at h
    convert h using 1
    funext n
    simp only [profileWordPolynomialEval, List.map_cons, List.sum_cons, map_add,
      map_smul, smul_eq_mul]
    ring

theorem squared_modulus_moment_difference_of_tree_errors (η : ℝ) (z : ℂ) (k : ℕ) :
    Tendsto (fun n => fockNormalizedMatrixTrace
      (fockRegularizedSquaredModulus (S.S n) (a n) η z ^ k) -
      fockNormalizedMatrixTrace (fockRegularizedSquaredModulus (T.S n) (a n) η z ^ k))
      atTop (nhds 0) := by
  simpa only [profileWordPolynomialEval_pow, regularizedModulusWordPolynomial_eval] using
    profile_polynomial_trace_difference_of_tree_errors S T hSymS hSymT a hTree
      (profileWordPolynomialPow (regularizedModulusWordPolynomial η z) k)

end EllipticLaw.Section5
