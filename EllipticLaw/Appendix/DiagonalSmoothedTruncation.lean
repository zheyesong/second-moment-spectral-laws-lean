module

public import EllipticLaw.Appendix.DiagonalCenteredTruncation

/-! # Appendix A.5: centered cube-smoothed diagonal laws -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
open Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def DiagonalLaw.smoothingRadius (D : DiagonalLaw) (m : ℕ) : ℝ≥0 :=
  1 + (2 * ‖D.supportInverse‖₊ + 1) * m

theorem DiagonalLaw.smoothingRadius_coe (D : DiagonalLaw) (m : ℕ) :
    (D.smoothingRadius m : ℝ) = 1 + (2 * ‖D.supportInverse‖ + 1) * m := by
  simp only [DiagonalLaw.smoothingRadius, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnnorm, NNReal.coe_natCast]

theorem DiagonalLaw.smoothingRadius_ge_one (D : DiagonalLaw) (m : ℕ) : (1 : ℝ) ≤ D.smoothingRadius m := by
  rw [D.smoothingRadius_coe]
  have h : 0 ≤ (2 * ‖D.supportInverse‖ + 1) * m := by positivity
  linarith

theorem DiagonalLaw.smoothingRadius_pos (D : DiagonalLaw) (m : ℕ) : (0 : ℝ) < D.smoothingRadius m :=
  lt_of_lt_of_le zero_lt_one (D.smoothingRadius_ge_one m)

def DiagonalLaw.smoothedTruncationLaw (D : DiagonalLaw) (m : ℕ) : Measure (Coordinates D.dim) :=
  cubeSmoothing (D.centeredTruncationLaw m) (D.smoothingRadius m)
    (smoothingProbability m (D.smoothingRadius m))

theorem DiagonalLaw.centeredTruncation_ae_mem_smoothingCube (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂D.centeredTruncationLaw m, x ∈ coordinateCube D.dim (D.smoothingRadius m) := by
  filter_upwards [D.centeredTruncation_norm_le m hm] with x hx
  apply norm_le_mem_coordinateCube
  have hR := D.smoothingRadius_coe m
  have hm0 : (0 : ℝ) ≤ m := by positivity
  linarith

theorem DiagonalLaw.smoothedTruncation_probability (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) : IsProbabilityMeasure (D.smoothedTruncationLaw m) := by
  have := cond_isProbabilityMeasure (μ := D.law) hm
  have : IsProbabilityMeasure (D.centeredTruncationLaw m) := centeredCoordinateLaw_probability _
  exact cubeSmoothing_probability _ (D.smoothingRadius_pos m) _ (smoothingProbability_le_one _ _)

theorem DiagonalLaw.smoothedTruncation_centered (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    (∫ x : Coordinates D.dim, x ∂D.smoothedTruncationLaw m) = 0 := by
  have := cond_isProbabilityMeasure (μ := D.law) hm
  have : IsProbabilityMeasure (D.centeredTruncationLaw m) := centeredCoordinateLaw_probability _
  exact cubeSmoothing_centered _ (D.smoothingRadius_pos m) _
    ((D.centeredTruncation_memLp m hm).integrable (by norm_num)) (D.centeredTruncation_centered m hm)

theorem DiagonalLaw.smoothedTruncation_ae_mem (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂D.smoothedTruncationLaw m, x ∈ coordinateCube D.dim (D.smoothingRadius m) :=
  cubeSmoothing_ae_mem _ _ _ (D.centeredTruncation_ae_mem_smoothingCube m hm)

theorem DiagonalLaw.smoothedTruncation_uniform_density_bound (D : DiagonalLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      D.smoothedTruncationLaw m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := D.centeredTruncation_uniform_density_bound
  refine ⟨C + 1, hC.mono (fun m hm => ?_)⟩
  exact cubeSmoothing_density_upper _ (D.smoothingRadius_ge_one m) _ C (smoothingProbability_le_one _ _) hm

theorem DiagonalLaw.smoothedTruncation_positive_density_on_cube (D : DiagonalLaw) (m : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ c • volume.restrict (coordinateCube D.dim (D.smoothingRadius m)) ≤
      D.smoothedTruncationLaw m := by
  refine ⟨_, cubeSmoothing_lower_coefficient_pos _ (smoothingProbability_pos _ _),
    cubeSmoothing_lower_coefficient_ne_top (D.smoothingRadius_pos m) _, cubeSmoothing_density_lower _ _ _⟩

theorem DiagonalLaw.smoothedTruncation_memLp (D : DiagonalLaw) (m : ℕ)
    (hm : D.law (D.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates D.dim => x) 2 (D.smoothedTruncationLaw m) :=
  memLp_lawMixture _ _ _ (D.centeredTruncation_memLp m hm) (uniformCube_memLp _ (D.smoothingRadius_pos m))

theorem DiagonalLaw.smoothingRadius_ge_nat (D : DiagonalLaw) (m : ℕ) : (m : ℝ) ≤ D.smoothingRadius m := by
  rw [D.smoothingRadius_coe]
  nlinarith [norm_nonneg D.supportInverse, show (0 : ℝ) ≤ m by positivity]

theorem DiagonalLaw.smoothingRadius_eventually_ge (D : DiagonalLaw) (B : ℝ) :
    ∀ᶠ m in atTop, B ≤ (D.smoothingRadius m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have h : (n : ℝ) ≤ m := by exact_mod_cast hm
  exact hn.trans (h.trans (D.smoothingRadius_ge_nat m))

theorem DiagonalLaw.smoothedTruncation_square_tendsto (D : DiagonalLaw) :
    Tendsto (fun m => ∫ x, ‖D.label x‖ ^ 2 ∂D.smoothedTruncationLaw m) atTop (nhds 1) := by
  apply cubeSmoothing_linear_square_tendsto D.centeredTruncationLaw D.label.toContinuousLinearMap
    D.smoothingRadius D.smoothingRadius_pos _ D.centeredTruncation_square_tendsto
  filter_upwards [exhaustion_eventually_positive_mass D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover] with m hm
  exact (D.centeredTruncation_memLp m hm).continuousLinearMap_comp D.label.toContinuousLinearMap

end EllipticLaw
