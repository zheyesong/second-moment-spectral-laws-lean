module

public import EllipticLaw.Appendix.ReciprocalPairIntegration
public import EllipticLaw.Appendix.PairResolventCovariance

/-! # Entry kernels for each orientation of a reciprocal pair -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairCovarianceKernel (i j : ι) (c1 c2 c3 c4 : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) : ℂ :=
  R p (Sum.inl i)*c1*R (Sum.inr j) q+
  R p (Sum.inl j)*c2*R (Sum.inr i) q+
  R p (Sum.inr j)*c3*R (Sum.inl i) q+
  R p (Sum.inr i)*c4*R (Sum.inl j) q

theorem pairCovarianceKernel_sandwich (i j : ι) (c1 c2 c3 c4 s : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) :
    (R*(s • (Matrix.single (Sum.inl i : ι ⊕ ι) (Sum.inr j : ι ⊕ ι) c1+
      Matrix.single (Sum.inl j) (Sum.inr i) c2+
      Matrix.single (Sum.inr j) (Sum.inl i) c3+
      Matrix.single (Sum.inr i) (Sum.inl j) c4))*R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) p q =
      s*pairCovarianceKernel i j c1 c2 c3 c4 R p q := by
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,matrix_single_sandwich_apply,pairCovarianceKernel]

theorem PairLaw.pairKernel_U (P : PairLaw) (i j : ι) (s : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) :
    (R*(s • (∫ x, P.U x • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law))*R) p q =
      s*pairCovarianceKernel i j P.selfCovarianceU P.tau 1 P.kappa R p q := by
  rw [P.integral_U_smul_pairAtom]
  exact pairCovarianceKernel_sandwich i j _ _ _ _ s R p q

theorem PairLaw.pairKernel_V (P : PairLaw) (i j : ι) (s : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) :
    (R*(s • (∫ x, P.V x • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law))*R) p q =
      s*pairCovarianceKernel i j P.tau P.selfCovarianceV (conj P.kappa) 1 R p q := by
  rw [P.integral_V_smul_pairAtom]
  exact pairCovarianceKernel_sandwich i j _ _ _ _ s R p q

theorem PairLaw.pairKernel_conjU (P : PairLaw) (i j : ι) (s : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) :
    (R*(s • (∫ x, conj (P.U x) • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law))*R) p q =
      s*pairCovarianceKernel i j 1 (conj P.kappa) (conj P.selfCovarianceU) (conj P.tau) R p q := by
  rw [P.integral_conjU_smul_pairAtom]
  exact pairCovarianceKernel_sandwich i j _ _ _ _ s R p q

theorem PairLaw.pairKernel_conjV (P : PairLaw) (i j : ι) (s : ℂ)
    (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (p q : ι ⊕ ι) :
    (R*(s • (∫ x, conj (P.V x) • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law))*R) p q =
      s*pairCovarianceKernel i j P.kappa 1 (conj P.tau) (conj P.selfCovarianceV) R p q := by
  rw [P.integral_conjV_smul_pairAtom]
  exact pairCovarianceKernel_sandwich i j _ _ _ _ s R p q

theorem reciprocal_pair_U_entry (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-(Real.sqrt (S e.1.1 e.1.2):ℂ)*P.U (w.2 e))*R w p q ∂sampleMeasure P D n)+
      (S e.1.1 e.1.2:ℂ)*(∫ w,
        pairCovarianceKernel e.1.1 e.1.2 P.selfCovarianceU P.tau 1 P.kappa (R w) p q
          ∂sampleMeasure P D n)‖ ≤ 48*M^3*(S e.1.1 e.1.2)*Real.sqrt (S e.1.1 e.1.2)/ξ.im^3 := by
  intro R
  have hh := reciprocal_pair_integration_entry P D S hS hsym e z P.U
    P.U.toContinuousLinearMap.continuous P.centered_U hM hu hu hv hξ p q
  dsimp only at hh
  simp_rw [P.pairKernel_U] at hh
  rw [integral_const_mul] at hh
  exact hh

theorem reciprocal_pair_V_entry (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-(Real.sqrt (S e.1.1 e.1.2):ℂ)*P.V (w.2 e))*R w p q ∂sampleMeasure P D n)+
      (S e.1.1 e.1.2:ℂ)*(∫ w,
        pairCovarianceKernel e.1.1 e.1.2 P.tau P.selfCovarianceV (conj P.kappa) 1 (R w) p q
          ∂sampleMeasure P D n)‖ ≤ 48*M^3*(S e.1.1 e.1.2)*Real.sqrt (S e.1.1 e.1.2)/ξ.im^3 := by
  intro R
  have hh := reciprocal_pair_integration_entry P D S hS hsym e z P.V
    P.V.toContinuousLinearMap.continuous P.centered_V hM hv hu hv hξ p q
  dsimp only at hh
  simp_rw [P.pairKernel_V] at hh
  rw [integral_const_mul] at hh
  exact hh

theorem reciprocal_pair_conjU_entry (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-(Real.sqrt (S e.1.1 e.1.2):ℂ)*conj (P.U (w.2 e)))*R w p q ∂sampleMeasure P D n)+
      (S e.1.1 e.1.2:ℂ)*(∫ w,
        pairCovarianceKernel e.1.1 e.1.2 1 (conj P.kappa) (conj P.selfCovarianceU) (conj P.tau) (R w) p q
          ∂sampleMeasure P D n)‖ ≤ 48*M^3*(S e.1.1 e.1.2)*Real.sqrt (S e.1.1 e.1.2)/ξ.im^3 := by
  intro R
  have hh := reciprocal_pair_integration_entry P D S hS hsym e z (fun x => conj (P.U x))
    P.U.toContinuousLinearMap.continuous.star (by rw [integral_conj,P.centered_U,map_zero]) hM (by simpa using! hu) hu hv hξ p q
  dsimp only at hh
  simp_rw [P.pairKernel_conjU] at hh
  rw [integral_const_mul] at hh
  exact hh

theorem reciprocal_pair_conjV_entry (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-(Real.sqrt (S e.1.1 e.1.2):ℂ)*conj (P.V (w.2 e)))*R w p q ∂sampleMeasure P D n)+
      (S e.1.1 e.1.2:ℂ)*(∫ w,
        pairCovarianceKernel e.1.1 e.1.2 P.kappa 1 (conj P.tau) (conj P.selfCovarianceV) (R w) p q
          ∂sampleMeasure P D n)‖ ≤ 48*M^3*(S e.1.1 e.1.2)*Real.sqrt (S e.1.1 e.1.2)/ξ.im^3 := by
  intro R
  have hh := reciprocal_pair_integration_entry P D S hS hsym e z (fun x => conj (P.V x))
    P.V.toContinuousLinearMap.continuous.star (by rw [integral_conj,P.centered_V,map_zero]) hM (by simpa using! hv) hu hv hξ p q
  dsimp only at hh
  simp_rw [P.pairKernel_conjV] at hh
  rw [integral_const_mul] at hh
  exact hh

end EllipticLaw
