module

public import EllipticLaw.Appendix.MatrixImageLaws
public import EllipticLaw.Appendix.UniformCubeCovariance
public import EllipticLaw.Appendix.CubeMomentConvergence

/-!
# Appendix A.5: realize a positive covariance by a bounded law with density

A linear image of a centered isotropic cube serves the same purpose as the
ellipsoid in the paper. It stays on the fixed real support and has the exact
prescribed covariance.
-/

@[expose] public section

noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal
open Matrix MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def standardizedCube (d : ℕ) : Measure (Coordinates d) := uniformCube d (Real.sqrt 3)

theorem sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt_three_ge_one : (1 : ℝ) ≤ Real.sqrt 3 := by
  nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

instance standardizedCube_probability (d : ℕ) : IsProbabilityMeasure (standardizedCube d) :=
  uniformCube_probability d sqrt_three_pos

theorem standardizedCube_memLp (d : ℕ) : MemLp (fun x : Coordinates d => x) 2 (standardizedCube d) :=
  uniformCube_memLp d sqrt_three_pos

theorem standardizedCube_centered (d : ℕ) : (∫ x : Coordinates d, x ∂standardizedCube d) = 0 :=
  uniformCube_centered d (Real.sqrt 3)

theorem standardizedCube_covariance (d : ℕ) :
    coordinateCovariance (standardizedCube d) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h := uniformCube_covariance d sqrt_three_pos
  have hr : (Real.sqrt (3 : ℝ)) ^ 2 / 3 = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hr, one_smul] at h
  exact h

theorem standardizedCube_density_bound (d : ℕ) : standardizedCube d ≤ volume :=
  uniformCube_density_le_one d sqrt_three_ge_one

def covarianceCubeLaw (Γ : Matrix (Fin d) (Fin d) ℝ) : Measure (Coordinates d) :=
  matrixImageLaw (standardizedCube d) (CFC.sqrt Γ)

instance covarianceCubeLaw_probability (Γ : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (covarianceCubeLaw Γ) := matrixImageLaw_probability _ _

theorem covarianceCubeLaw_memLp (Γ : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun x : Coordinates d => x) 2 (covarianceCubeLaw Γ) :=
  matrixImageLaw_memLp _ _ (standardizedCube_memLp d)

theorem covarianceCubeLaw_centered (Γ : Matrix (Fin d) (Fin d) ℝ) :
    (∫ x : Coordinates d, x ∂covarianceCubeLaw Γ) = 0 :=
  matrixImageLaw_centered _ _ ((standardizedCube_memLp d).integrable (by norm_num)) (standardizedCube_centered d)

theorem covarianceCubeLaw_product_memLp (Γ : Matrix (Fin d) (Fin d) ℝ)
    (L K : Coordinates d →L[ℝ] ℂ) : MemLp (fun x => L x * K x) 2 (covarianceCubeLaw Γ) := by
  unfold covarianceCubeLaw matrixImageLaw
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  have h := uniformCube_product_memLp
    (L.comp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt Γ)))
    (K.comp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt Γ))) sqrt_three_pos
  exact h

theorem covarianceCubeLaw_covariance (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosSemidef) :
    coordinateCovariance (covarianceCubeLaw Γ) = Γ := by
  have hs := (CFC.sqrt_nonneg Γ).posSemidef.isHermitian
  have ht : (CFC.sqrt Γ).transpose = CFC.sqrt Γ := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using
      congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hs.eq
  rw [covarianceCubeLaw, matrixImageLaw_covariance _ _ (standardizedCube_memLp d),
    standardizedCube_covariance, mul_one, ht, ← pow_two, CFC.sq_sqrt Γ hΓ.nonneg]

theorem covarianceCubeLaw_norm_le (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosSemidef) :
    ∀ᵐ x ∂covarianceCubeLaw Γ, ‖x‖ ≤ Real.sqrt ‖Γ‖ * (((d : ℝ) + 1) * Real.sqrt 3) := by
  unfold covarianceCubeLaw matrixImageLaw
  apply (ae_map_iff (by fun_prop) (measurableSet_le measurable_norm measurable_const)).mpr
  filter_upwards [uniformCube_norm_le d sqrt_three_pos.le] with x hx
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt Γ)).le_opNorm_of_le hx
  rw [Matrix.l2_opNorm_toEuclideanCLM, CFC.norm_sqrt Γ hΓ.nonneg] at h
  exact h

theorem covarianceCubeLaw_density_bound (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) :
    covarianceCubeLaw Γ ≤ ENNReal.ofReal |(CFC.sqrt Γ).det⁻¹| • volume := by
  have hs : (CFC.sqrt Γ).PosDef := (IsStrictlyPositive.sqrt Γ hΓ.isStrictlyPositive).posDef
  have h := matrixImageLaw_density_bound (standardizedCube d) (CFC.sqrt Γ) 1
    (by simpa only [one_smul] using standardizedCube_density_bound d) hs.det_pos.ne'
  simpa only [covarianceCubeLaw, one_mul] using h

end EllipticLaw
