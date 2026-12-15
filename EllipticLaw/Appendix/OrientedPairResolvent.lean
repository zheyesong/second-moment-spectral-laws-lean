module

public import EllipticLaw.Appendix.ReciprocalPairKernels

/-! # Resolvent integration identities indexed by an oriented matrix entry -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.orientedSelfCovariance (P : PairLaw) {n : ℕ} (i j : Fin n) : ℂ :=
  if i < j then P.selfCovarianceU else P.selfCovarianceV

def PairLaw.orientedCrossCovariance (P : PairLaw) {n : ℕ} (i j : Fin n) : ℂ :=
  if i < j then P.kappa else conj P.kappa

def PairLaw.orientedLowerSelfCovariance (P : PairLaw) {n : ℕ} (i j : Fin n) : ℂ :=
  if i < j then conj P.selfCovarianceV else conj P.selfCovarianceU

theorem PairLaw.orientedSelfCovariance_norm_le (P : PairLaw) {n : ℕ} (i j : Fin n) :
    ‖P.orientedSelfCovariance i j‖ ≤ 1 := by
  unfold PairLaw.orientedSelfCovariance
  split_ifs <;> first | exact P.selfCovarianceU_norm_le | exact P.selfCovarianceV_norm_le

theorem PairLaw.orientedCrossCovariance_norm_le (P : PairLaw) {n : ℕ} (i j : Fin n) :
    ‖P.orientedCrossCovariance i j‖ ≤ 1 := by
  unfold PairLaw.orientedCrossCovariance
  split_ifs <;> simpa only [norm_star,Complex.norm_conj] using! P.kappa_lt_one.le

theorem PairLaw.orientedLowerSelfCovariance_norm_le (P : PairLaw) {n : ℕ} (i j : Fin n) :
    ‖P.orientedLowerSelfCovariance i j‖ ≤ 1 := by
  unfold PairLaw.orientedLowerSelfCovariance
  split_ifs
  · simpa only [norm_star,Complex.norm_conj] using! P.selfCovarianceV_norm_le
  · simpa only [norm_star,Complex.norm_conj] using! P.selfCovarianceU_norm_le

def upperPairResolventKernel (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inr j) (Sum.inl i)*P.orientedSelfCovariance i j*R (Sum.inr j) q+
  R (Sum.inr j) (Sum.inl j)*P.tau*R (Sum.inr i) q+
  R (Sum.inr j) (Sum.inr j)*R (Sum.inl i) q+
  R (Sum.inr j) (Sum.inr i)*P.orientedCrossCovariance i j*R (Sum.inl j) q

def lowerPairResolventKernel (P : PairLaw) {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin n) (q : Fin n ⊕ Fin n) : ℂ :=
  R (Sum.inl j) (Sum.inl i)*P.orientedCrossCovariance i j*R (Sum.inr j) q+
  R (Sum.inl j) (Sum.inl j)*R (Sum.inr i) q+
  R (Sum.inl j) (Sum.inr j)*(conj P.tau)*R (Sum.inl i) q+
  R (Sum.inl j) (Sum.inr i)*P.orientedLowerSelfCovariance i j*R (Sum.inl j) q

theorem reciprocal_upper_pair_integration (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (i j : Fin n) (hij : i≠j) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-reciprocalMatrix P D S w i j)*R w (Sum.inr j) q ∂sampleMeasure P D n)+
      (S i j:ℂ)*(∫ w, upperPairResolventKernel P (R w) i j q ∂sampleMeasure P D n)‖ ≤
      48*M^3*S i j*Real.sqrt (S i j)/ξ.im^3 := by
  intro R
  by_cases hlt : i < j
  · let e : UpperEdge n := ⟨(i,j),hlt⟩
    have hh := reciprocal_pair_U_entry P D S hS hsym e z hM hu hv hξ (Sum.inr j) q
    dsimp only [e] at hh
    simpa only [reciprocalMatrix,hlt,dif_pos,neg_mul,upperPairResolventKernel,
      PairLaw.orientedSelfCovariance,PairLaw.orientedCrossCovariance,ite_true,
      pairCovarianceKernel,mul_one] using! hh
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
    let e : UpperEdge n := ⟨(j,i),hgt⟩
    have hh := reciprocal_pair_V_entry P D S hS hsym e z hM hu hv hξ (Sum.inr j) q
    dsimp only [e] at hh
    change ‖(∫ w, (-(Real.sqrt (S j i):ℂ)*P.V (w.2 e))*R w (Sum.inr j) q
      ∂sampleMeasure P D n)+(S j i:ℂ)*(∫ w,
        pairCovarianceKernel j i P.tau P.selfCovarianceV (conj P.kappa) 1 (R w) (Sum.inr j) q ∂sampleMeasure P D n)‖ ≤ _ at hh
    have hK (w : SampleSpace P D n) :
        pairCovarianceKernel j i P.tau P.selfCovarianceV (conj P.kappa) 1 (R w) (Sum.inr j) q =
          upperPairResolventKernel P (R w) i j q := by
      simp only [pairCovarianceKernel,upperPairResolventKernel,PairLaw.orientedSelfCovariance,
        PairLaw.orientedCrossCovariance,hlt,ite_false]
      ring
    simp_rw [hK,hsym j i] at hh
    simpa only [reciprocalMatrix,hlt,hgt,dif_neg,dif_pos,neg_mul] using! hh

theorem reciprocal_lower_pair_integration (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (i j : Fin n) (hij : i≠j) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (q : Fin n ⊕ Fin n) :
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    ‖(∫ w, (-conj (reciprocalMatrix P D S w j i))*R w (Sum.inl j) q ∂sampleMeasure P D n)+
      (S i j:ℂ)*(∫ w, lowerPairResolventKernel P (R w) i j q ∂sampleMeasure P D n)‖ ≤
      48*M^3*S i j*Real.sqrt (S i j)/ξ.im^3 := by
  intro R
  by_cases hlt : i < j
  · let e : UpperEdge n := ⟨(i,j),hlt⟩
    have hh := reciprocal_pair_conjV_entry P D S hS hsym e z hM hu hv hξ (Sum.inl j) q
    dsimp only [e] at hh
    change ‖(∫ w, (-(Real.sqrt (S i j):ℂ)*conj (P.V (w.2 e)))*R w (Sum.inl j) q
      ∂sampleMeasure P D n)+(S i j:ℂ)*(∫ w,
        pairCovarianceKernel i j P.kappa 1 (conj P.tau) (conj P.selfCovarianceV) (R w) (Sum.inl j) q ∂sampleMeasure P D n)‖ ≤ _ at hh
    have hK (w : SampleSpace P D n) :
        pairCovarianceKernel i j P.kappa 1 (conj P.tau) (conj P.selfCovarianceV)
          (R w) (Sum.inl j) q = lowerPairResolventKernel P (R w) i j q := by
      simp only [pairCovarianceKernel,lowerPairResolventKernel,PairLaw.orientedLowerSelfCovariance,
        PairLaw.orientedCrossCovariance,hlt,ite_true,mul_one]
    simp_rw [hK] at hh
    have hnot : ¬ j < i := not_lt_of_ge hlt.le
    simpa only [reciprocalMatrix,hnot,hlt,dif_neg,dif_pos,map_mul,Complex.conj_ofReal,
      neg_mul,hsym j i] using! hh
  · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
    let e : UpperEdge n := ⟨(j,i),hgt⟩
    have hh := reciprocal_pair_conjU_entry P D S hS hsym e z hM hu hv hξ (Sum.inl j) q
    dsimp only [e] at hh
    change ‖(∫ w, (-(Real.sqrt (S j i):ℂ)*conj (P.U (w.2 e)))*R w (Sum.inl j) q
      ∂sampleMeasure P D n)+(S j i:ℂ)*(∫ w,
        pairCovarianceKernel j i 1 (conj P.kappa) (conj P.selfCovarianceU) (conj P.tau) (R w) (Sum.inl j) q ∂sampleMeasure P D n)‖ ≤ _ at hh
    have hK (w : SampleSpace P D n) :
        pairCovarianceKernel j i 1 (conj P.kappa) (conj P.selfCovarianceU) (conj P.tau)
          (R w) (Sum.inl j) q = lowerPairResolventKernel P (R w) i j q := by
      simp only [pairCovarianceKernel,lowerPairResolventKernel,PairLaw.orientedLowerSelfCovariance,
        PairLaw.orientedCrossCovariance,hlt,ite_false]
      ring
    simp_rw [hK,hsym j i] at hh
    simpa only [reciprocalMatrix,hgt,dif_pos,map_mul,Complex.conj_ofReal,neg_mul,hsym j i] using! hh

end EllipticLaw
