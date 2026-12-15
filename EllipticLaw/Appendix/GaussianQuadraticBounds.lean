module

public import EllipticLaw.Appendix.CenteredGaussianRepresentation

/-! # Dimension independent covariance bounds for independent Gaussian blocks -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def HasCenteredQuadraticBound {d : ℕ} (μ : Measure (Coordinates d)) (C : ℝ) : Prop :=
  (∫ x : Coordinates d, x ∂μ)=0 ∧
    ∀ L : Coordinates d →L[ℝ] ℝ, (∫ x, (L x)^2 ∂μ) ≤ C*‖L‖^2

theorem centered_linear_mean {d : ℕ} (μ : Measure (Coordinates d))
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) [IsProbabilityMeasure μ]
    (hc : (∫ x : Coordinates d, x ∂μ)=0) (L : Coordinates d →L[ℝ] ℝ) :
    (∫ x, L x ∂μ)=0 := by
  have h := L.integral_comp_comm (hμ.integrable (by norm_num))
  rw [hc,map_zero] at h
  exact h

theorem HasCenteredQuadraticBound.of_norm_secondMoment {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (hc : (∫ x : Coordinates d, x ∂μ)=0) :
    HasCenteredQuadraticBound μ (∫ x : Coordinates d, ‖x‖^2 ∂μ) := by
  refine ⟨hc,?_⟩
  intro L
  have hlp := hμ.continuousLinearMap_comp L
  have hh := integral_mono hlp.integrable_sq
    ((memLp_norm_square_integrable hμ).const_mul (‖L‖^2)) (fun x => by
      have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
      simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using! h)
  change (∫ x, (L x)^2 ∂μ) ≤ ∫ x, ‖L‖^2*‖x‖^2 ∂μ at hh
  rw [integral_const_mul] at hh
  simpa only [mul_comm] using! hh

instance euclideanProductLaw_isGaussian {n m : ℕ} (μ : Measure (Coordinates n))
    (ν : Measure (Coordinates m)) [IsGaussian μ] [IsGaussian ν] :
    IsGaussian (euclideanProductLaw μ ν) := by
  unfold euclideanProductLaw
  infer_instance

instance euclideanBlockLaw_isGaussian {d : ℕ} (μ : Measure (Coordinates d)) [IsGaussian μ] (k : ℕ) :
    IsGaussian (euclideanBlockLaw μ k) := by
  induction k with
  | zero => simp only [euclideanBlockLaw]; infer_instance
  | succ k ih =>
    haveI := ih
    exact euclideanProductLaw_isGaussian _ _

theorem euclideanProductLaw_centered {n m : ℕ} (μ : Measure (Coordinates n))
    (ν : Measure (Coordinates m)) [IsGaussian μ] [IsGaussian ν]
    (hμ : (∫ x : Coordinates n, x ∂μ)=0) (hν : (∫ y : Coordinates m, y ∂ν)=0) :
    (∫ x : Coordinates (n+m), x ∂euclideanProductLaw μ ν)=0 := by
  let E := (euclideanAppend n m).toContinuousLinearMap
  unfold euclideanProductLaw
  rw [integral_map (f := fun x : Coordinates (n+m) => x) (by fun_prop) aestronglyMeasurable_id]
  change (∫ p, E p ∂μ.prod ν)=0
  rw [integral_continuousLinearMap_prod IsGaussian.integrable_id IsGaussian.integrable_id]
  rw [(E.comp (ContinuousLinearMap.inl ℝ (Coordinates n) (Coordinates m))).integral_comp_comm
      (φ := fun x : Coordinates n => x)
      (IsGaussian.integrable_id (μ := μ)),
    (E.comp (ContinuousLinearMap.inr ℝ (Coordinates n) (Coordinates m))).integral_comp_comm
      (φ := fun x : Coordinates m => x)
      (IsGaussian.integrable_id (μ := ν)),hμ,hν,map_zero,map_zero,zero_add]

theorem HasCenteredQuadraticBound.euclidean_product {n m : ℕ}
    (μ : Measure (Coordinates n)) (ν : Measure (Coordinates m)) [IsGaussian μ] [IsGaussian ν]
    {C D : ℝ} (hμ : HasCenteredQuadraticBound μ C) (hν : HasCenteredQuadraticBound ν D) :
    HasCenteredQuadraticBound (euclideanProductLaw μ ν) (max C D) := by
  have hcenter := euclideanProductLaw_centered μ ν hμ.1 hν.1
  refine ⟨hcenter,?_⟩
  intro L
  let E := (euclideanAppend n m).toContinuousLinearMap
  let A := L.comp (E.comp (ContinuousLinearMap.inl ℝ (Coordinates n) (Coordinates m)))
  let B := L.comp (E.comp (ContinuousLinearMap.inr ℝ (Coordinates n) (Coordinates m)))
  have hiμ : MemLp (fun x : Coordinates n => x) 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
  have hiν : MemLp (fun x : Coordinates m => x) 2 ν := IsGaussian.memLp_id ν 2 (by norm_num)
  have hip : MemLp (fun x : Coordinates (n+m) => x) 2 (euclideanProductLaw μ ν) :=
    IsGaussian.memLp_id _ 2 (by norm_num)
  have hv := variance_dual_prod hiμ hiν (L := L.comp E)
  change variance (L.comp E) (μ.prod ν) = variance (fun x => A x) μ+variance (fun x => B x) ν at hv
  have he : variance L (euclideanProductLaw μ ν) = variance (L.comp E) (μ.prod ν) := by
    exact variance_map (by fun_prop) (by fun_prop)
  rw [variance_eq_sub (hip.continuousLinearMap_comp L),
    centered_linear_mean _ hip hcenter L,zero_pow (by decide : 2≠0),sub_zero] at he
  rw [variance_eq_sub (hiμ.continuousLinearMap_comp A),
    variance_eq_sub (hiν.continuousLinearMap_comp B),
    centered_linear_mean μ hiμ hμ.1 A,centered_linear_mean ν hiν hν.1 B,
    zero_pow (by decide : 2≠0),sub_zero,sub_zero] at hv
  have henergy : ‖A‖^2+‖B‖^2=‖L‖^2 := euclideanAppend_dual_norm_square L
  calc
    _ = (∫ x, (A x)^2 ∂μ)+(∫ x, (B x)^2 ∂ν) := he.trans hv
    _ ≤ C*‖A‖^2+D*‖B‖^2 := add_le_add (hμ.2 A) (hν.2 B)
    _ ≤ max C D*(‖A‖^2+‖B‖^2) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left C D) (sq_nonneg ‖A‖)
      have h2 := mul_le_mul_of_nonneg_right (le_max_right C D) (sq_nonneg ‖B‖)
      nlinarith
    _ = _ := by rw [henergy]

theorem HasCenteredQuadraticBound.independent_blocks {d : ℕ}
    (μ : Measure (Coordinates d)) [IsGaussian μ] {C : ℝ} (hC : 0 ≤ C)
    (hμ : HasCenteredQuadraticBound μ C) (k : ℕ) :
    HasCenteredQuadraticBound (euclideanBlockLaw μ k) C := by
  induction k with
  | zero =>
    refine ⟨by simp [euclideanBlockLaw],?_⟩
    intro L
    simp only [euclideanBlockLaw,integral_dirac,map_zero,zero_pow (by decide : 2≠0)]
    positivity
  | succ k ih =>
    have h := ih.euclidean_product (euclideanBlockLaw μ k) μ hμ
    simpa only [max_self] using! h

end EllipticLaw
