module

public import EllipticLaw.Appendix.StablePositivePolynomial
public import Mathlib.Analysis.RCLike.Lemmas

/-! # Real-rooted specializations of positive stable homogeneous polynomials -/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realFirstSpecialization {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (x : Fin n → ℝ) : Polynomial ℝ :=
  Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ n p)

theorem realFirstSpecialization_eval {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    (realFirstSpecialization p x).eval t = MvPolynomial.eval (Fin.cons t x) p :=
  (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm

theorem realFirstSpecialization_complex_eval {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) ℝ) (x : Fin n → ℝ) (t : ℂ) :
    (realFirstSpecialization p x).aeval t =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Fin.cons t (fun i => (x i : ℂ))) p := by
  rw [← firstSpecialization_eval]
  have hmap : (realFirstSpecialization p x).map (algebraMap ℝ ℂ) =
      firstSpecialization p (fun i => (x i : ℂ)) := by
    unfold realFirstSpecialization firstSpecialization
    rw [Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp
  rw [← Polynomial.eval_map_algebraMap, hmap]

theorem PositiveHomogeneous.eval_nonneg {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : PositiveHomogeneous p d) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq']
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp.coeff_nonneg a)
    (Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _)))

theorem PositiveHomogeneous.eval_pos_of_coordinate {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : PositiveHomogeneous p d)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin n) (hi : 0 < x i) :
    0 < MvPolynomial.eval x p := by
  let a : Fin n →₀ ℕ := Finsupp.single i d
  have ha : 0 < p.coeff a := hp.coeff_pos a (by simp [a])
  have hs : a ∈ p.support := MvPolynomial.mem_support_iff.mpr ha.ne'
  rw [MvPolynomial.eval_eq']
  have hterm : 0 < p.coeff a * ∏ j, x j ^ a j := by
    have heq : (∏ j, x j ^ a j) = x i ^ d := by
      rw [← Finsupp.prod_pow]
      simp [a]
    rw [heq]
    exact mul_pos ha (pow_pos hi _)
  exact hterm.trans_le (Finset.single_le_sum
    (fun b _ => mul_nonneg (hp.coeff_nonneg b)
      (Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _))) hs)

theorem PositiveHomogeneous.real_specialization_zero_pos {n : ℕ}
    {p : MvPolynomial (Fin (n+2)) ℝ} (hp : PositiveHomogeneous p (n+2))
    (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i) :
    0 < (realFirstSpecialization p x).eval 0 := by
  rw [realFirstSpecialization_eval]
  apply hp.eval_pos_of_coordinate (Fin.cons 0 x) (fun i => Fin.cases (le_refl 0) (fun j => (hx j).le) i) 1
  exact hx 0

theorem StrongUpperStable.real_specialization_no_nonreal_root {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : StrongUpperStable p)
    (x : Fin n → ℝ) (t : ℂ)
    (ht : (realFirstSpecialization p x).aeval t = 0) : t.im = 0 := by
  have hupper : ∀ z : ℂ, 0 < z.im → (realFirstSpecialization p x).aeval z ≠ 0 := by
    intro z hz
    rw [realFirstSpecialization_complex_eval]
    apply hp
    · intro i
      exact Fin.cases hz.le (fun _ => le_refl 0) i
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Complex.ofReal_im, Finset.sum_const_zero, add_zero] using hz
  apply le_antisymm
  · exact le_of_not_gt (fun h => hupper t h ht)
  · by_contra h
    have him : 0 < (conj t).im := by simp only [Complex.conj_im]; linarith
    apply hupper (conj t) him
    rw [Polynomial.aeval_conj, ht, map_zero]

theorem StrongUpperStable.real_specialization_splits {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : StrongUpperStable p)
    (x : Fin n → ℝ) : (realFirstSpecialization p x).Splits := by
  apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro z hz
  have hz0 : (realFirstSpecialization p x).aeval z = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact (Polynomial.mem_roots'.mp hz).2
  have hi := hp.real_specialization_no_nonreal_root x z hz0
  exact ⟨z.re, Complex.ext (by simp) (by simpa using hi.symm)⟩

theorem StrongUpperStable.real_specialization_roots_neg {n : ℕ}
    {p : MvPolynomial (Fin (n+2)) ℝ} (hp : StrongUpperStable p)
    (hpos : PositiveHomogeneous p (n+2)) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 < x i) (r : ℝ) (hr : r ∈ (realFirstSpecialization p x).roots) : r < 0 := by
  have hr0 := (Polynomial.mem_roots'.mp hr).2
  by_contra h
  have heval : 0 < MvPolynomial.eval (Fin.cons r x) p :=
    hpos.eval_pos_of_coordinate (Fin.cons r x)
      (fun i => Fin.cases (le_of_not_gt h) (fun j => (hx j).le) i) 1 (hx 0)
  rw [← realFirstSpecialization_eval, hr0] at heval
  exact lt_irrefl 0 heval

end EllipticLaw
