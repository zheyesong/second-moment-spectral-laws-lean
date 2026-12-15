module

public import EllipticLaw.Appendix.OrientedPairResolvent
public import EllipticLaw.Appendix.ProfileResolventErrors

/-! # Vanishing pseudo-covariance errors in the finite row equations -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_resolvent_half_kernel_norm
    (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (a b : ι ⊕ ι) (upper lower : Bool)
    (s : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, s i ≤ ε)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (t : Finset ι) :
    ‖∑ i ∈ t, (s i:ℂ)*(hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a*
      c i*hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b)‖ ≤ ε/ξ.im^2 := by
  calc
    _ ≤ ∑ i ∈ t, ‖(s i:ℂ)*(hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a*
        c i*hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ t, s i*‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a‖*
        ‖hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs i)]
      calc
        _ ≤ s i*(‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a‖*1*
          ‖hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b‖) := by
          apply mul_le_mul_of_nonneg_left _ (hs i)
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ ∑ i, s i*‖hermitianResolvent H ξ (if upper then Sum.inl i else Sum.inr i) a‖*
        ‖hermitianResolvent H ξ (if lower then Sum.inl i else Sum.inr i) b‖ :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => by have hsi := hs i; positivity)
    _ ≤ ε/ξ.im^2 := weighted_resolvent_half_columns H hH hξ a b upper lower s hε hs hb

def upperPairResolventExtra (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inr j) (Sum.inl i)*P.orientedSelfCovariance i j*R (Sum.inr j) q+
  R (Sum.inr j) (Sum.inr i)*P.orientedCrossCovariance i j*R (Sum.inl j) q

def lowerPairResolventExtra (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inl j) (Sum.inl i)*P.orientedCrossCovariance i j*R (Sum.inr j) q+
  R (Sum.inl j) (Sum.inr i)*P.orientedLowerSelfCovariance i j*R (Sum.inl j) q

theorem upperPairResolventExtra_profile_bound (P : PairLaw) {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (i : Fin n) (q : Fin n ⊕ Fin n)
    (t : Finset (Fin n)) :
    ‖∑ j ∈ t, (S i j:ℂ)*upperPairResolventExtra P (hermitianResolvent H ξ) i j q‖ ≤
      2*ε/ξ.im^2 := by
  simp only [upperPairResolventExtra,mul_add,Finset.sum_add_distrib]
  have h1 := weighted_resolvent_half_kernel_norm H hH hξ (Sum.inl i) q false false
    (S i) hε (hS i) (hb i) (P.orientedSelfCovariance i) (P.orientedSelfCovariance_norm_le i) t
  have h2 := weighted_resolvent_half_kernel_norm H hH hξ (Sum.inr i) q false true
    (S i) hε (hS i) (hb i) (P.orientedCrossCovariance i) (P.orientedCrossCovariance_norm_le i) t
  simp only [Bool.false_eq_true,ite_false,ite_true] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem lowerPairResolventExtra_profile_bound (P : PairLaw) {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (hH : H.IsHermitian)
    {ξ : ℂ} (hξ : 0 < ξ.im) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (i : Fin n) (q : Fin n ⊕ Fin n)
    (t : Finset (Fin n)) :
    ‖∑ j ∈ t, (S i j:ℂ)*lowerPairResolventExtra P (hermitianResolvent H ξ) i j q‖ ≤
      2*ε/ξ.im^2 := by
  simp only [lowerPairResolventExtra,mul_add,Finset.sum_add_distrib]
  have h1 := weighted_resolvent_half_kernel_norm H hH hξ (Sum.inl i) q true false
    (S i) hε (hS i) (hb i) (P.orientedCrossCovariance i) (P.orientedCrossCovariance_norm_le i) t
  have h2 := weighted_resolvent_half_kernel_norm H hH hξ (Sum.inr i) q true true
    (S i) hε (hS i) (hb i) (P.orientedLowerSelfCovariance i) (P.orientedLowerSelfCovariance_norm_le i) t
  simp only [Bool.false_eq_true,ite_false,ite_true] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end EllipticLaw
