module

public import EllipticLaw.Appendix.CubeMomentConvergence
public import EllipticLaw.Appendix.CenteredTruncationMoments

/-! # Appendix A.5: concrete centered cube-smoothed truncations of the pair law -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.smoothingRadius (P : PairLaw) (m : ℕ) : ℝ≥0 :=
  1 + (2 * ‖P.supportInverse‖₊ + 1) * m

theorem PairLaw.smoothingRadius_coe (P : PairLaw) (m : ℕ) :
    (P.smoothingRadius m : ℝ) = 1 + (2 * ‖P.supportInverse‖ + 1) * m := by
  simp only [PairLaw.smoothingRadius, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnnorm, NNReal.coe_natCast]

theorem PairLaw.smoothingRadius_ge_one (P : PairLaw) (m : ℕ) : (1 : ℝ) ≤ P.smoothingRadius m := by
  rw [P.smoothingRadius_coe]
  have h : 0 ≤ (2 * ‖P.supportInverse‖ + 1) * m := by positivity
  linarith

theorem PairLaw.smoothingRadius_pos (P : PairLaw) (m : ℕ) : (0 : ℝ) < P.smoothingRadius m :=
  lt_of_lt_of_le zero_lt_one (P.smoothingRadius_ge_one m)

def PairLaw.smoothedTruncationLaw (P : PairLaw) (m : ℕ) : Measure (Coordinates P.dim) :=
  cubeSmoothing (P.centeredTruncationLaw m) (P.smoothingRadius m)
    (smoothingProbability m (P.smoothingRadius m))

theorem PairLaw.centeredTruncation_ae_mem_smoothingCube (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂P.centeredTruncationLaw m, x ∈ coordinateCube P.dim (P.smoothingRadius m) := by
  filter_upwards [P.centeredTruncation_norm_le m hm] with x hx
  apply norm_le_mem_coordinateCube
  have hR := P.smoothingRadius_coe m
  have hm0 : (0 : ℝ) ≤ m := by positivity
  linarith

theorem PairLaw.smoothedTruncation_probability (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) : IsProbabilityMeasure (P.smoothedTruncationLaw m) := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  have : IsProbabilityMeasure (P.centeredTruncationLaw m) := centeredCoordinateLaw_probability _
  exact cubeSmoothing_probability _ (P.smoothingRadius_pos m) _ (smoothingProbability_le_one _ _)

theorem PairLaw.smoothedTruncation_centered (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    (∫ x : Coordinates P.dim, x ∂P.smoothedTruncationLaw m) = 0 := by
  have := cond_isProbabilityMeasure (μ := P.law) hm
  have : IsProbabilityMeasure (P.centeredTruncationLaw m) := centeredCoordinateLaw_probability _
  exact cubeSmoothing_centered _ (P.smoothingRadius_pos m) _
    ((P.centeredTruncation_memLp m hm).integrable (by norm_num)) (P.centeredTruncation_centered m hm)

theorem PairLaw.smoothedTruncation_ae_mem (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    ∀ᵐ x ∂P.smoothedTruncationLaw m, x ∈ coordinateCube P.dim (P.smoothingRadius m) :=
  cubeSmoothing_ae_mem _ _ _ (P.centeredTruncation_ae_mem_smoothingCube m hm)

theorem PairLaw.smoothedTruncation_uniform_density_bound (P : PairLaw) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop,
      P.smoothedTruncationLaw m ≤ (C : ℝ≥0∞) • volume := by
  obtain ⟨C, hC⟩ := P.centeredTruncation_uniform_density_bound
  refine ⟨C + 1, hC.mono (fun m hm => ?_)⟩
  exact cubeSmoothing_density_upper _ (P.smoothingRadius_ge_one m) _ C (smoothingProbability_le_one _ _) hm

theorem PairLaw.smoothedTruncation_positive_density_on_cube (P : PairLaw) (m : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ c • volume.restrict (coordinateCube P.dim (P.smoothingRadius m)) ≤
      P.smoothedTruncationLaw m := by
  refine ⟨_, cubeSmoothing_lower_coefficient_pos _ (smoothingProbability_pos _ _),
    cubeSmoothing_lower_coefficient_ne_top (P.smoothingRadius_pos m) _, cubeSmoothing_density_lower _ _ _⟩

theorem PairLaw.smoothedTruncation_memLp (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x : Coordinates P.dim => x) 2 (P.smoothedTruncationLaw m) :=
  memLp_lawMixture _ _ _ (P.centeredTruncation_memLp m hm) (uniformCube_memLp _ (P.smoothingRadius_pos m))

theorem PairLaw.smoothedTruncation_UV_memLp (P : PairLaw) (m : ℕ)
    (hm : P.law (P.truncationSet m) ≠ 0) :
    MemLp (fun x => P.U x * P.V x) 2 (P.smoothedTruncationLaw m) :=
  memLp_lawMixture _ _ _ (P.centeredTruncation_UV_memLp m hm)
    (uniformCube_product_memLp P.U.toContinuousLinearMap P.V.toContinuousLinearMap (P.smoothingRadius_pos m))

theorem PairLaw.smoothingRadius_ge_nat (P : PairLaw) (m : ℕ) : (m : ℝ) ≤ P.smoothingRadius m := by
  rw [P.smoothingRadius_coe]
  nlinarith [norm_nonneg P.supportInverse, show (0 : ℝ) ≤ m by positivity]

theorem PairLaw.smoothingRadius_eventually_ge (P : PairLaw) (B : ℝ) :
    ∀ᶠ m in atTop, B ≤ (P.smoothingRadius m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have h : (n : ℝ) ≤ m := by exact_mod_cast hm
  exact hn.trans (h.trans (P.smoothingRadius_ge_nat m))

theorem PairLaw.smoothedTruncation_U_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x‖ ^ 2 ∂P.smoothedTruncationLaw m) atTop (nhds 1) := by
  apply cubeSmoothing_linear_square_tendsto P.centeredTruncationLaw P.U.toContinuousLinearMap
    P.smoothingRadius P.smoothingRadius_pos _ P.centeredTruncation_U_square_tendsto
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (P.centeredTruncation_memLp m hm).continuousLinearMap_comp P.U.toContinuousLinearMap

theorem PairLaw.smoothedTruncation_V_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.V x‖ ^ 2 ∂P.smoothedTruncationLaw m) atTop (nhds 1) := by
  apply cubeSmoothing_linear_square_tendsto P.centeredTruncationLaw P.V.toContinuousLinearMap
    P.smoothingRadius P.smoothingRadius_pos _ P.centeredTruncation_V_square_tendsto
  filter_upwards [exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover] with m hm
  exact (P.centeredTruncation_memLp m hm).continuousLinearMap_comp P.V.toContinuousLinearMap

theorem PairLaw.smoothedTruncation_UV_square_tendsto (P : PairLaw) :
    Tendsto (fun m => ∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.smoothedTruncationLaw m) atTop
      (nhds (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law)) :=
  cubeSmoothing_product_square_tendsto P.centeredTruncationLaw P.U.toContinuousLinearMap P.V.toContinuousLinearMap
    P.smoothingRadius P.smoothingRadius_pos
    ((exhaustion_eventually_positive_mass P.law P.truncationSet P.truncationSet_measurable
      P.truncationSet_monotone P.truncationSet_cover).mono (fun m hm => P.centeredTruncation_UV_memLp m hm))
    P.centeredTruncation_UV_square_tendsto

end EllipticLaw
