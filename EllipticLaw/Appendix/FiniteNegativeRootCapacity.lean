module

public import EllipticLaw.Appendix.NegativeRootCapacity
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Multiset.Fintype

/-! # Degree-sensitive capacity bounds for negative-rooted polynomials -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem finite_prod_le_mean_pow {ι : Type*} [Fintype ι]
    (hn : 0 < Fintype.card ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ((∑ i, x i) / Fintype.card ι) ^ Fintype.card ι := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ)) x
    (fun _ _ => zero_le_one) (by simpa using hnR) (fun i _ => hx i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul] at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hx i)) _) h (Fintype.card ι)
  have he : ((∏ i, x i) ^ ((Fintype.card ι : ℝ)⁻¹)) ^ Fintype.card ι = ∏ i, x i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg (fun i _ => hx i)),
      inv_mul_cancel₀ hnR.ne', Real.rpow_one]
  rwa [he] at hpow

theorem multiset_prod_one_add_le_mean_pow (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x)
    (hn : 0 < s.card) :
    (s.map (fun x => 1 + x)).prod ≤ (1 + s.sum / s.card) ^ s.card := by
  classical
  have hh := finite_prod_le_mean_pow (ι := s) (by simpa only [Multiset.card_coe] using hn)
    (fun x : s => 1 + (x : ℝ)) (fun x => by have hx := hs (x : ℝ) Multiset.coe_mem; linarith)
  have hp : (∏ x : s, (1 + (x : ℝ))) = (s.map (fun x => 1 + x)).prod := by
    change ((Finset.univ : Finset s).val.map (fun x : s => 1 + (x : ℝ))).prod = _
    rw [Multiset.map_univ]
  have hsum : (∑ x : s, (x : ℝ)) = s.sum := by
    change ((Finset.univ : Finset s).val.map (fun x : s => (x : ℝ))).sum = _
    rw [Multiset.map_univ_coe]
  rw [hp, Finset.sum_add_distrib, hsum, Multiset.card_coe] at hh
  have hnR : (0 : ℝ) < s.card := by exact_mod_cast hn
  simpa only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul,
    mul_one, add_div, div_self hnR.ne'] using hh

theorem polynomial_negative_roots_eval_le_mean_pow (P : Polynomial ℝ) (hP : P.Splits)
    (hroots : ∀ r ∈ P.roots, r < 0) (hzero : 0 < P.eval 0)
    (hn : 0 < P.natDegree) (t : ℝ) (ht : 0 ≤ t) :
    P.eval t ≤ P.eval 0 *
      (1 + t * (P.derivative.eval 0 / P.eval 0) / P.natDegree) ^ P.natDegree := by
  have hd := hP.eval_derivative_div_eval_of_ne_zero hzero.ne'
  simp only [zero_sub, one_div] at hd
  rw [polynomial_negative_roots_factor P hP hroots t]
  apply mul_le_mul_of_nonneg_left _ hzero.le
  have hb := multiset_prod_one_add_le_mean_pow (P.roots.map (fun r => t / (-r)))
    (by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact div_nonneg ht (neg_nonneg.mpr (hroots r hr).le))
    (by simpa only [Multiset.card_map, ← hP.natDegree_eq_card_roots] using hn)
  simp only [Multiset.map_map, Function.comp_def, Multiset.card_map,
    ← hP.natDegree_eq_card_roots] at hb
  convert hb using 1
  rw [hd, ← Multiset.sum_map_mul_left]
  congr 3

theorem polynomial_negative_roots_finite_capacity {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℝ) (hP : P.Splits) (hdeg : P.natDegree = n + 1)
    (hroots : ∀ r ∈ P.roots, r < 0) (hzero : 0 < P.eval 0)
    (hder : 0 < P.derivative.eval 0) (C : ℝ)
    (hcap : ∀ t : ℝ, 0 < t → C * t ≤ P.eval t) :
    C * ((n : ℝ) / (n + 1)) ^ n ≤ P.derivative.eval 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  let d := P.derivative.eval 0 / P.eval 0
  let t := ((n : ℝ) + 1) / (d * n)
  have hd : 0 < d := div_pos hder hzero
  have ht : 0 < t := by dsimp [t]; positivity
  have hlo := hcap t ht
  have hup := polynomial_negative_roots_eval_le_mean_pow P hP hroots hzero (by omega) t ht.le
  rw [hdeg] at hup
  have he : 1 + t * (P.derivative.eval 0 / P.eval 0) / (n + 1 : ℕ) =
      ((n : ℝ) + 1) / n := by
    change 1 + t * d / (n + 1 : ℕ) = _
    dsimp [t]
    push_cast
    field_simp
    <;> ring
  rw [he] at hup
  let k := ((n : ℝ) / (n + 1)) ^ n
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    C * ((n : ℝ) / (n + 1)) ^ n = (C * t) * (t⁻¹ * k) := by
      dsimp [k]
      field_simp
    _ ≤ (P.eval 0 * (((n : ℝ) + 1) / n) ^ (n + 1)) * (t⁻¹ * k) :=
      mul_le_mul_of_nonneg_right (hlo.trans hup) (mul_nonneg (inv_nonneg.mpr ht.le) hk)
    _ = P.derivative.eval 0 := by
      dsimp [t, k, d]
      rw [pow_succ, div_pow, div_pow]
      field_simp [hnR.ne', hn1.ne', hzero.ne', hder.ne']
      <;> ring

end EllipticLaw
