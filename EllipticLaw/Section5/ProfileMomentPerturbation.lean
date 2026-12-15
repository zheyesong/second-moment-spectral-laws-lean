module

public import EllipticLaw.Section5.ProfileWordCStarEmbedding
public import EllipticLaw.Section5.PlaneTreePerturbationLimits
public import EllipticLaw.Section5.RegularizedSquaredModulusMoments

/-! # Vanishing averaged profile perturbations preserve actual symmetric Fock moments -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable (S T : GeneralProfileSequence)
  (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
  {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
  (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M)
  (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
  (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
  (hDiff : Tendsto (fun n => averageProfileDifference (S.S n) (T.S n)) atTop (nhds 0))

include hM hA hRowsS hRowsT hColsT ha hDiff

theorem finite_plane_tree_difference_tendsto (ts : List MarkedPlaneTree) :
    Tendsto (fun n => (ts.map (fun t => markedPlaneWeight t (S.S n) (a n))).sum -
      (ts.map (fun t => markedPlaneWeight t (T.S n) (a n))).sum) atTop (nhds 0) := by
  induction ts with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  | cons t ts ih =>
    have ht := markedPlaneWeight_difference_tendsto S T hM hA hRowsS hRowsT hColsT a ha hDiff t
    have hh := ht.add ih
    simp only [add_zero] at hh
    convert hh using 1
    funext n
    simp only [List.map_cons, List.sum_cons]
    ring

include hSymS hSymT

theorem profileCStarWord_trace_difference_tendsto (W : List ProfileStarLetter) :
    Tendsto (fun n => fockNormalizedMatrixTrace (profileCStarWord (S.S n) (a n) W) -
      fockNormalizedMatrixTrace (profileCStarWord (T.S n) (a n) W)) atTop (nhds 0) := by
  simp_rw [profileCStarWord_trace_eq_treeValue _ (S.nonneg _) (hSymS _),
    profileCStarWord_trace_eq_treeValue _ (T.nonneg _) (hSymT _)]
  exact finite_plane_tree_difference_tendsto S T hM hA hRowsS hRowsT hColsT a ha hDiff
    (profileWordTreeExpansion W)

theorem profileWordPolynomial_trace_difference_tendsto (P : ProfileWordPolynomial) :
    Tendsto (fun n => fockNormalizedMatrixTrace (profileWordPolynomialEval (S.S n) (a n) P) -
      fockNormalizedMatrixTrace (profileWordPolynomialEval (T.S n) (a n) P)) atTop (nhds 0) := by
  induction P with
  | nil => simpa [profileWordPolynomialEval] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  | cons p P ih =>
    have hp := (profileCStarWord_trace_difference_tendsto S T hSymS hSymT hM hA
      hRowsS hRowsT hColsT a ha hDiff p.2).const_mul p.1
    have hh := hp.add ih
    simp only [mul_zero, add_zero] at hh
    convert hh using 1
    funext n
    simp only [profileWordPolynomialEval, List.map_cons, List.sum_cons, map_add,
      map_smul, smul_eq_mul]
    ring

theorem regularizedSquaredModulus_moment_difference_tendsto (η : ℝ) (z : ℂ) (k : ℕ) :
    Tendsto (fun n => fockNormalizedMatrixTrace
      (fockRegularizedSquaredModulus (S.S n) (a n) η z ^ k) -
      fockNormalizedMatrixTrace (fockRegularizedSquaredModulus (T.S n) (a n) η z ^ k))
      atTop (nhds 0) := by
  simpa only [profileWordPolynomialEval_pow, regularizedModulusWordPolynomial_eval] using
    profileWordPolynomial_trace_difference_tendsto S T hSymS hSymT hM hA
      hRowsS hRowsT hColsT a ha hDiff
      (profileWordPolynomialPow (regularizedModulusWordPolynomial η z) k)

end EllipticLaw.Section5
