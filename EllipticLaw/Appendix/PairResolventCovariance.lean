module

public import EllipticLaw.Appendix.SparseHermitianBlocks
public import EllipticLaw.Appendix.LocalCycleGram

/-! # Exact reciprocal-pair covariance matrices in a resolvent expansion -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.selfCovarianceU (P : PairLaw) : ℂ := ∫ x, P.U x*P.U x ∂P.law

def PairLaw.selfCovarianceV (P : PairLaw) : ℂ := ∫ x, P.V x*P.V x ∂P.law

theorem PairLaw.selfCovarianceU_norm_le (P : PairLaw) : ‖P.selfCovarianceU‖ ≤ 1 := by
  have hh := norm_integral_le_integral_norm (f := fun x => P.U x*P.U x) (μ := P.law)
  have he : (fun x => ‖P.U x*P.U x‖) = (fun x => ‖P.U x‖^2) := by
    funext x
    rw [norm_mul,pow_two]
  rw [he,P.variance_U] at hh
  exact hh

theorem PairLaw.selfCovarianceV_norm_le (P : PairLaw) : ‖P.selfCovarianceV‖ ≤ 1 := by
  have hh := norm_integral_le_integral_norm (f := fun x => P.V x*P.V x) (μ := P.law)
  have he : (fun x => ‖P.V x*P.V x‖) = (fun x => ‖P.V x‖^2) := by
    funext x
    rw [norm_mul,pow_two]
  rw [he,P.variance_V] at hh
  exact hh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PairLaw.integral_U_smul_pairAtom (P : PairLaw) (i j : ι) :
    (∫ x, P.U x • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law) =
      Matrix.single (Sum.inl i) (Sum.inr j) P.selfCovarianceU+
      Matrix.single (Sum.inl j) (Sum.inr i) P.tau+
      Matrix.single (Sum.inr j) (Sum.inl i) 1+
      Matrix.single (Sum.inr i) (Sum.inl j) P.kappa := by
  have hh := integral_smul_hermitianPairAtom P.law i j P.U P.U P.V
    (P.memLp_U.integrable_mul P.memLp_U) P.integrable_UV
    (complex_gram_integrable P.memLp_U P.memLp_U) P.integrable_U_conjV
  simpa only [PairLaw.selfCovarianceU,PairLaw.tau,PairLaw.kappa,P.integral_U_conjU] using hh

theorem PairLaw.integral_V_smul_pairAtom (P : PairLaw) (i j : ι) :
    (∫ x, P.V x • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law) =
      Matrix.single (Sum.inl i) (Sum.inr j) P.tau+
      Matrix.single (Sum.inl j) (Sum.inr i) P.selfCovarianceV+
      Matrix.single (Sum.inr j) (Sum.inl i) (conj P.kappa)+
      Matrix.single (Sum.inr i) (Sum.inl j) 1 := by
  have hh := integral_smul_hermitianPairAtom P.law i j P.V P.U P.V
    (P.memLp_V.integrable_mul P.memLp_U) (P.memLp_V.integrable_mul P.memLp_V)
    (complex_gram_integrable P.memLp_V P.memLp_U)
    (complex_gram_integrable P.memLp_V P.memLp_V)
  have ht : (∫ x, P.V x*P.U x ∂P.law) = P.tau := by simp only [PairLaw.tau,mul_comm]
  have hk : (∫ x, P.V x*conj (P.U x) ∂P.law) = conj P.kappa := by
    rw [PairLaw.kappa,← integral_conj]
    congr 1
    funext x
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  simpa only [ht,hk,PairLaw.selfCovarianceV,P.integral_V_conjV] using hh

theorem PairLaw.integral_conjU_smul_pairAtom (P : PairLaw) (i j : ι) :
    (∫ x, conj (P.U x) • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law) =
      Matrix.single (Sum.inl i) (Sum.inr j) 1+
      Matrix.single (Sum.inl j) (Sum.inr i) (conj P.kappa)+
      Matrix.single (Sum.inr j) (Sum.inl i) (conj P.selfCovarianceU)+
      Matrix.single (Sum.inr i) (Sum.inl j) (conj P.tau) := by
  have hh := integral_smul_hermitianPairAtom P.law i j (fun x => conj (P.U x)) P.U P.V
    (P.memLp_U.star.integrable_mul P.memLp_U) (P.memLp_U.star.integrable_mul P.memLp_V)
    (P.memLp_U.star.integrable_mul P.memLp_U.star)
    (P.memLp_U.star.integrable_mul P.memLp_V.star)
  have h1 : (∫ x, conj (P.U x)*P.U x ∂P.law) = 1 := by
    simpa only [mul_comm] using P.integral_U_conjU
  have h2 : (∫ x, conj (P.U x)*P.V x ∂P.law) = conj P.kappa := by
    rw [PairLaw.kappa,← integral_conj]
    congr 1
    funext x
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  have h3 : (∫ x, conj (P.U x)*conj (P.U x) ∂P.law) = conj P.selfCovarianceU := by
    simp only [PairLaw.selfCovarianceU,← map_mul,integral_conj]
  have h4 : (∫ x, conj (P.U x)*conj (P.V x) ∂P.law) = conj P.tau := by
    simp only [PairLaw.tau,← map_mul,integral_conj]
  simpa only [h1,h2,h3,h4] using hh

theorem PairLaw.integral_conjV_smul_pairAtom (P : PairLaw) (i j : ι) :
    (∫ x, conj (P.V x) • hermitianPairAtom i j (P.U x) (P.V x) ∂P.law) =
      Matrix.single (Sum.inl i) (Sum.inr j) P.kappa+
      Matrix.single (Sum.inl j) (Sum.inr i) 1+
      Matrix.single (Sum.inr j) (Sum.inl i) (conj P.tau)+
      Matrix.single (Sum.inr i) (Sum.inl j) (conj P.selfCovarianceV) := by
  have hh := integral_smul_hermitianPairAtom P.law i j (fun x => conj (P.V x)) P.U P.V
    (P.memLp_V.star.integrable_mul P.memLp_U) (P.memLp_V.star.integrable_mul P.memLp_V)
    (P.memLp_V.star.integrable_mul P.memLp_U.star)
    (P.memLp_V.star.integrable_mul P.memLp_V.star)
  have h1 : (∫ x, conj (P.V x)*P.U x ∂P.law) = P.kappa := by
    simp only [PairLaw.kappa,mul_comm]
  have h2 : (∫ x, conj (P.V x)*P.V x ∂P.law) = 1 := by
    simpa only [mul_comm] using P.integral_V_conjV
  have h3 : (∫ x, conj (P.V x)*conj (P.U x) ∂P.law) = conj P.tau := by
    simp only [PairLaw.tau,← map_mul,integral_conj,mul_comm]
  have h4 : (∫ x, conj (P.V x)*conj (P.V x) ∂P.law) = conj P.selfCovarianceV := by
    simp only [PairLaw.selfCovarianceV,← map_mul,integral_conj]
  simpa only [h1,h2,h3,h4] using hh

end EllipticLaw
