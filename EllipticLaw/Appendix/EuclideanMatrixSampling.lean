module

public import EllipticLaw.Appendix.EuclideanBlockSampling
public import EllipticLaw.Appendix.ReciprocalGridEnergy

/-! # Euclidean coordinates with exactly the actual reciprocal matrix law -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def matrixEuclideanDimension (P : PairLaw) (D : DiagonalLaw) (n : ℕ) : ℕ :=
  euclideanBlockDimension P.dim (n * n) + euclideanBlockDimension D.dim n

def matrixCoordinateLaw (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Measure (Coordinates (matrixEuclideanDimension P D n)) :=
  euclideanProductLaw (euclideanBlockLaw P.law (n * n)) (euclideanBlockLaw D.law n)

instance matrixCoordinateLaw_probability (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    IsProbabilityMeasure (matrixCoordinateLaw P D n) := by
  have hp := euclideanBlockLaw_probability P.law (n * n)
  have hd := euclideanBlockLaw_probability D.law n
  exact euclideanProductLaw_probability (euclideanBlockLaw P.law (n * n)) (euclideanBlockLaw D.law n)

def euclideanMatrixSample (P : PairLaw) (D : DiagonalLaw) (n : ℕ)
    (x : Coordinates (matrixEuclideanDimension P D n)) : SampleSpace P D n :=
  let p := (euclideanAppend (euclideanBlockDimension P.dim (n * n))
    (euclideanBlockDimension D.dim n)).symm x
  (euclideanUnpack D.dim n p.2,
    fun e => euclideanUnpack P.dim (n * n) p.1 (finProdFinEquiv e.1))

theorem euclideanMatrixSample_measurable (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Measurable (euclideanMatrixSample P D n) := by
  have hp := (euclideanUnpack_continuous P.dim (n * n)).measurable
  have hd := (euclideanUnpack_continuous D.dim n).measurable
  unfold euclideanMatrixSample
  fun_prop

theorem euclideanMatrixSample_measurePreserving (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    MeasurePreserving (euclideanMatrixSample P D n) (matrixCoordinateLaw P D n) (sampleMeasure P D n) := by
  have hs := (euclideanAppend_measurePreserving (euclideanBlockLaw P.law (n * n))
    (euclideanBlockLaw D.law n)).symm
      (euclideanAppend (euclideanBlockDimension P.dim (n * n))
        (euclideanBlockDimension D.dim n)).toHomeomorph.toMeasurableEquiv
  have hu := (euclideanUnpack_measurePreserving P.law (n * n)).prod
    (euclideanUnpack_measurePreserving D.law n)
  have he : MeasurePreserving
      (fun x : Fin (n * n) → Coordinates P.dim => fun e : UpperEdge n => x (finProdFinEquiv e.1))
      (Measure.pi (fun _ : Fin (n * n) => P.law)) (Measure.pi (fun _ : UpperEdge n => P.law)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [infinitePi_eq_pi] using!
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin (n * n) => P.law)
        (f := fun e : UpperEdge n => finProdFinEquiv e.1)
        (finProdFinEquiv.injective.comp Subtype.val_injective))
  have hh := (measurePreserving_swap (μ := Measure.pi (fun _ : UpperEdge n => P.law))
    (ν := Measure.pi (fun _ : Fin n => D.law))).comp
      ((he.prod (MeasurePreserving.id _)).comp (hu.comp hs))
  exact hh

def reciprocalMatrixLinear (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    SampleSpace P D n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := reciprocalMatrix P D S
  map_add' x y := by
    ext i j
    by_cases hij : i < j <;> by_cases hji : j < i <;>
      simp [reciprocalMatrix, hij, hji, map_add, mul_add]
  map_smul' c x := by
    ext i j
    by_cases hij : i < j <;> by_cases hji : j < i <;>
      simp [reciprocalMatrix, hij, hji, map_smul, mul_left_comm]

def euclideanMatrixSampleLinear (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Coordinates (matrixEuclideanDimension P D n) →ₗ[ℝ] SampleSpace P D n where
  toFun := euclideanMatrixSample P D n
  map_add' x y := by
    apply Prod.ext
    · simp [euclideanMatrixSample, map_add, euclideanUnpack_add]
    · funext e
      simp [euclideanMatrixSample, map_add, euclideanUnpack_add]
  map_smul' c x := by
    apply Prod.ext
    · simp [euclideanMatrixSample, map_smul, euclideanUnpack_smul]
    · funext e
      simp [euclideanMatrixSample, map_smul, euclideanUnpack_smul]

def euclideanReciprocalMatrixLinear (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n)) :
    Coordinates (matrixEuclideanDimension P D n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (reciprocalMatrixLinear P D S).comp (euclideanMatrixSampleLinear P D n)

theorem euclideanReciprocalMatrix_energy (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ i j, S i j ≤ ε) (x : Coordinates (matrixEuclideanDimension P D n)) :
    matrixFrobeniusSq (euclideanReciprocalMatrixLinear P D S x) ≤
      (2 * supportForwardConstant P D) * ε * ‖x‖ ^ 2 := by
  let p := (euclideanAppend (euclideanBlockDimension P.dim (n * n))
    (euclideanBlockDimension D.dim n)).symm x
  let u := euclideanUnpack D.dim n p.2
  let v := fun i j : Fin n => euclideanUnpack P.dim (n * n) p.1 (finProdFinEquiv (i, j))
  have hh := reciprocalGridMatrix_frobenius_energy P D S hS hε hbound u v
  have hgrid : (∑ i, ∑ j, ‖v i j‖ ^ 2) = ‖p.1‖ ^ 2 := by
    calc
      _ = ∑ q : Fin n × Fin n, ‖euclideanUnpack P.dim (n * n) p.1 (finProdFinEquiv q)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      _ = ∑ k : Fin (n * n), ‖euclideanUnpack P.dim (n * n) p.1 k‖ ^ 2 := by
        simpa using! ((finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).sum_comp
          (fun k => ‖euclideanUnpack P.dim (n * n) p.1 k‖ ^ 2))
      _ = _ := euclideanUnpack_norm_square _ _ _
  have hdiag : (∑ i, ‖u i‖ ^ 2) = ‖p.2‖ ^ 2 := euclideanUnpack_norm_square _ _ _
  rw [hgrid, hdiag, add_comm, euclideanSplit_norm_square] at hh
  exact hh

end EllipticLaw
