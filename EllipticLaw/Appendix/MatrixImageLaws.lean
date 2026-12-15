module

public import EllipticLaw.Appendix.CovariancePositivity
public import EllipticLaw.Appendix.LawMixtures

/-! # Appendix A.5: real linear images preserve centering and transform covariance exactly -/

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false

def matrixImageLaw (μ : Measure (Coordinates d)) (A : Matrix (Fin d) (Fin d) ℝ) : Measure (Coordinates d) :=
  Measure.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) μ

instance matrixImageLaw_probability (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (A : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (matrixImageLaw μ A) := by
  unfold matrixImageLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem matrixImageLaw_memLp (μ : Measure (Coordinates d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    MemLp (fun x : Coordinates d => x) 2 (matrixImageLaw μ A) := by
  unfold matrixImageLaw
  apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
  exact hμ.continuousLinearMap_comp _

theorem matrixImageLaw_centered (μ : Measure (Coordinates d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hμ : Integrable (fun x : Coordinates d => x) μ)
    (hc : (∫ x : Coordinates d, x ∂μ) = 0) :
    (∫ x : Coordinates d, x ∂matrixImageLaw μ A) = 0 := by
  unfold matrixImageLaw
  rw [integral_map (f := fun x : Coordinates d => x) (by fun_prop) aestronglyMeasurable_id,
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).integral_comp_comm hμ, hc, map_zero]

theorem matrixImageLaw_covariance (μ : Measure (Coordinates d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    coordinateCovariance (matrixImageLaw μ A) = A * coordinateCovariance μ * A.transpose := by
  have hp (k l : Fin d) : Integrable (fun x : Coordinates d => x k * x l) μ :=
    (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)).integrable_mul
      (hμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l))
  ext i j
  unfold coordinateCovariance matrixImageLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he (x : Coordinates d) :
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) x) i *
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) x) j =
      ∑ k, ∑ l, (A i k * A j l) * (x k * x l) := by
    change (∑ k, A i k * x k) * (∑ l, A j l * x l) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hp k l).const_mul (A i k * A j l)))]
  simp_rw [integral_finsetSum _ (fun l _ => (hp _ l).const_mul _), integral_const_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem matrixCoordinateMap_det (A : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).toLinearMap = A.det := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toLin _ A

theorem matrixImageLaw_density_bound (μ : Measure (Coordinates d))
    (A : Matrix (Fin d) (Fin d) ℝ) (C : ℝ≥0∞) (hC : μ ≤ C • volume) (hA : A.det ≠ 0) :
    matrixImageLaw μ A ≤ (C * ENNReal.ofReal |A.det⁻¹|) • volume := by
  have hd : LinearMap.det (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).toLinearMap ≠ 0 := by
    rw [matrixCoordinateMap_det]
    exact hA
  have hv := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Coordinates d)) hd
  rw [matrixCoordinateMap_det] at hv
  have hv' : Measure.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) volume =
      ENNReal.ofReal |A.det⁻¹| • volume := by
    convert! hv using 1
  have h := Measure.map_mono hC (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).measurable
  rw [Measure.map_smul _ (by fun_prop), hv', smul_smul] at h
  exact h

end EllipticLaw
