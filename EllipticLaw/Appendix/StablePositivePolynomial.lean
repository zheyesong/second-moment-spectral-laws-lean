module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Algebra.BigOperators.Finsupp.Fin

/-! # Positive homogeneous polynomials and upper half-plane stability

The coefficient-extraction framework for a coarse permanent capacity bound.
The stability condition includes the boundary in each coordinate, with at least
one coordinate strictly above the real axis. Strictly positive products of
linear forms satisfy this stronger condition.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure PositiveHomogeneous {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ) : Prop where
  homogeneous : p.IsHomogeneous d
  coeff_pos : ∀ a : Fin n →₀ ℕ, a.degree = d → 0 < p.coeff a

def StrongUpperStable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 ≤ (z i).im) → 0 < ∑ i, (z i).im →
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p ≠ 0

def firstSpecialization {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (z : Fin n → ℂ) : Polynomial ℂ :=
  Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z)
    (MvPolynomial.finSuccEquiv ℝ n p)

def firstCoefficient {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ) :
    MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1

theorem finsupp_degree_cons {n : ℕ} (a : Fin n →₀ ℕ) (k : ℕ) :
    (a.cons k).degree = k + a.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero,
    Finsupp.cons_succ]

theorem PositiveHomogeneous.coeff_nonneg {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : PositiveHomogeneous p d) (a : Fin n →₀ ℕ) : 0 ≤ p.coeff a := by
  by_cases ha : a.degree = d
  · exact (hp.coeff_pos a ha).le
  · rw [hp.homogeneous.coeff_eq_zero ha]

theorem PositiveHomogeneous.firstCoefficient {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1)) :
    PositiveHomogeneous (firstCoefficient p) n := by
  refine ⟨hp.homogeneous.finSuccEquiv_coeff_isHomogeneous 1 n (by omega), ?_⟩
  intro a ha
  rw [EllipticLaw.firstCoefficient, MvPolynomial.finSuccEquiv_coeff_coeff]
  apply hp.coeff_pos
  rw [finsupp_degree_cons, ha]
  omega

theorem firstSpecialization_eval {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (z : Fin n → ℂ) (t : ℂ) :
    (firstSpecialization p z).eval t =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Fin.cons t z) p := by
  let f : MvPolynomial (Fin (n+1)) ℝ →+* ℂ :=
    (Polynomial.evalRingHom t).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z)).comp
        (MvPolynomial.finSuccEquiv ℝ n).toRingHom)
  have hf : f = MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Fin.cons t z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [f, MvPolynomial.finSuccEquiv_apply]
      · simp [f, MvPolynomial.finSuccEquiv_apply]
  exact congrArg (fun h : MvPolynomial (Fin (n+1)) ℝ →+* ℂ => h p) hf

theorem firstSpecialization_coeff {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (z : Fin n → ℂ) (k : ℕ) :
    (firstSpecialization p z).coeff k =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) z ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := by
  simp only [firstSpecialization, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]

theorem firstSpecialization_derivative_zero {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) ℝ) (z : Fin n → ℂ) :
    (firstSpecialization p z).derivative.eval 0 =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) z (firstCoefficient p) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp [firstSpecialization_coeff, firstCoefficient]

theorem PositiveHomogeneous.top_coefficient {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1)) :
    ∃ a : ℝ, 0 < a ∧ (MvPolynomial.finSuccEquiv ℝ n p).coeff (n+1) = MvPolynomial.C a := by
  let q := (MvPolynomial.finSuccEquiv ℝ n p).coeff (n+1)
  have hq : q.IsHomogeneous 0 := hp.homogeneous.finSuccEquiv_coeff_isHomogeneous (n+1) 0 (by omega)
  have hqC : q = MvPolynomial.C (q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hq)
  refine ⟨q.coeff 0, ?_, hqC⟩
  dsimp only [q]
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  apply hp.coeff_pos
  simp [finsupp_degree_cons]

theorem PositiveHomogeneous.ne_zero {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1)) : p ≠ 0 := by
  obtain ⟨a, ha, heq⟩ := hp.top_coefficient
  intro hz
  simp [hz] at heq
  have : a = 0 := by simpa using (congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff 0) heq).symm
  exact ha.ne' this

theorem PositiveHomogeneous.specialization_natDegree {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : PositiveHomogeneous p (n+1))
    (z : Fin n → ℂ) : (firstSpecialization p z).natDegree = n+1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · calc
      (firstSpecialization p z).natDegree ≤ (MvPolynomial.finSuccEquiv ℝ n p).natDegree :=
        Polynomial.natDegree_map_le
      _ = p.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv p
      _ ≤ p.totalDegree := MvPolynomial.degreeOf_le_totalDegree p 0
      _ = n+1 := hp.homogeneous.totalDegree hp.ne_zero
  · obtain ⟨a, ha, heq⟩ := hp.top_coefficient
    rw [firstSpecialization_coeff, heq, MvPolynomial.eval₂_C]
    simpa using ha.ne'

theorem StrongUpperStable.specialization_no_upper_root {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : StrongUpperStable p)
    (z : Fin n → ℂ) (hz : ∀ i, 0 ≤ (z i).im) (hs : 0 < ∑ i, (z i).im)
    (t : ℂ) (ht : 0 ≤ t.im) : (firstSpecialization p z).eval t ≠ 0 := by
  rw [firstSpecialization_eval]
  apply hp
  · intro i
    exact Fin.cases ht hz i
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linarith

theorem StrongUpperStable.firstCoefficient {n : ℕ}
    {p : MvPolynomial (Fin (n+1)) ℝ} (hp : StrongUpperStable p)
    (hpos : PositiveHomogeneous p (n+1)) : StrongUpperStable (firstCoefficient p) := by
  intro z hz hs
  rw [← firstSpecialization_derivative_zero]
  let P := firstSpecialization p z
  have hd : P.natDegree = n+1 := hpos.specialization_natDegree z
  have hdeg : 0 < P.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    omega
  have hder : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have hroots : P.rootSet ℂ ⊆ {w : ℂ | w.im < 0} := by
    intro w hw
    have hw0 := (Polynomial.mem_rootSet.mp hw).2
    rw [Polynomial.coe_aeval_eq_eval] at hw0
    by_contra h
    exact hp.specialization_no_upper_root z hz hs w (le_of_not_gt h) hw0
  have hconv : Convex ℝ {w : ℂ | w.im < 0} :=
    (convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap
  intro hzero
  have hmem : (0 : ℂ) ∈ P.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
    exact ⟨hder, hzero⟩
  have hout := convexHull_min hroots hconv
    (Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg hmem)
  simpa using hout

end EllipticLaw
