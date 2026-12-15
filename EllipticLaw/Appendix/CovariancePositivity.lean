module

public import EllipticLaw.Appendix.CoordinateMoments

/-! # Appendix A.5: bounded density gives positive covariance on the support -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal Matrix
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

theorem boundedDensity_linear_kernel_null {d : ℕ} (μ : Measure (Coordinates d))
    (hμ : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (L : Coordinates d →ₗ[ℝ] ℝ) (hL : L ≠ 0) : μ (LinearMap.ker L) = 0 := by
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro h
    exact hL (LinearMap.ker_eq_top.mp h)
  have hv := addHaar_submodule (volume : Measure (Coordinates d)) (LinearMap.ker L) hk
  obtain ⟨C, hC⟩ := hμ
  have h := hC (LinearMap.ker L)
  have hz : μ (LinearMap.ker L) ≤ 0 := by
    simpa only [Measure.smul_apply, smul_eq_mul, hv, mul_zero] using h
  exact nonpos_iff_eq_zero.mp hz

theorem boundedDensity_linear_square_pos {d : ℕ} (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : ∃ C : ℝ≥0, μ ≤ (C : ℝ≥0∞) • volume)
    (L : Coordinates d →ₗ[ℝ] ℝ) (hL : L ≠ 0) (hLp : MemLp L 2 μ) :
    0 < ∫ x, (L x) ^ 2 ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hLp.integrable_sq).mpr
  have hs : Function.support (fun x => (L x) ^ 2) = (LinearMap.ker L : Set (Coordinates d))ᶜ := by
    ext x
    simp [Function.support, LinearMap.mem_ker]
  have hk := boundedDensity_linear_kernel_null μ hμ L hL
  have hm : MeasurableSet (LinearMap.ker L : Set (Coordinates d)) :=
    (LinearMap.ker L).closed_of_finiteDimensional.measurableSet
  rw [hs, measure_compl hm (by rw [hk]; exact ENNReal.zero_ne_top), hk]
  simp

theorem realProjection_ne_zero {d : ℕ} {a : Coordinates d} (ha : a ≠ 0) :
    (innerSL ℝ a).toLinearMap ≠ 0 := by
  intro h
  have he := congrArg (fun L : Coordinates d →ₗ[ℝ] ℝ => L a) h
  change inner ℝ a a = 0 at he
  exact ha (inner_self_eq_zero.mp he)

theorem PairLaw.projection_second_moment_pos (P : PairLaw) {a : Coordinates P.dim} (ha : a ≠ 0) :
    0 < ∫ x, (inner ℝ a x) ^ 2 ∂P.law :=
  boundedDensity_linear_square_pos P.law P.bounded_density (innerSL ℝ a).toLinearMap
    (realProjection_ne_zero ha) (P.memLp_realProjection a)

theorem DiagonalLaw.projection_second_moment_pos (D : DiagonalLaw) {a : Coordinates D.dim} (ha : a ≠ 0) :
    0 < ∫ x, (inner ℝ a x) ^ 2 ∂D.law :=
  boundedDensity_linear_square_pos D.law D.bounded_density (innerSL ℝ a).toLinearMap
    (realProjection_ne_zero ha) (D.memLp_realProjection a)

def coordinateCovariance {d : ℕ} (μ : Measure (Coordinates d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ x, x i * x j ∂μ

theorem coordinateCovariance_symmetric {d : ℕ} (μ : Measure (Coordinates d)) :
    (coordinateCovariance μ).IsSymm := by
  ext i j
  simp only [coordinateCovariance, Matrix.transpose_apply, mul_comm]

theorem realProjection_square_expansion {d : ℕ} (a : Fin d → ℝ) (x : Coordinates d) :
    (inner ℝ (WithLp.toLp 2 a) x) ^ 2 = ∑ i, ∑ j, (a i * a j) * (x i * x j) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coordinateCovariance_quadratic {d : ℕ} (μ : Measure (Coordinates d))
    (hprod : ∀ i j, Integrable (fun x : Coordinates d => x i * x j) μ) (a : Fin d → ℝ) :
    star a ⬝ᵥ ((coordinateCovariance μ) *ᵥ a) = ∫ x, (inner ℝ (WithLp.toLp 2 a) x) ^ 2 ∂μ := by
  simp_rw [realProjection_square_expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hprod i j).const_mul (a i * a j)))]
  simp_rw [integral_finsetSum _ (fun j _ => (hprod _ j).const_mul _), integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, coordinateCovariance]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem PairLaw.coordinateCovariance_posDef (P : PairLaw) : (coordinateCovariance P.law).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, coordinateCovariance, mul_comm]
  · intro a ha
    rw [coordinateCovariance_quadratic P.law P.integrable_realCoordinateProduct]
    apply P.projection_second_moment_pos
    intro hz
    apply ha
    have h := congrArg WithLp.ofLp hz
    simpa using h

theorem DiagonalLaw.coordinateCovariance_posDef (D : DiagonalLaw) : (coordinateCovariance D.law).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, coordinateCovariance, mul_comm]
  · intro a ha
    rw [coordinateCovariance_quadratic D.law D.integrable_realCoordinateProduct]
    apply D.projection_second_moment_pos
    intro hz
    apply ha
    have h := congrArg WithLp.ofLp hz
    simpa using h

end EllipticLaw
