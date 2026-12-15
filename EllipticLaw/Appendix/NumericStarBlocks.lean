module

public import EllipticLaw.Appendix.RealStarCoefficients
public import EllipticLaw.Appendix.ConcatenatedCoordinateConcentration

/-! # Numeric Euclidean dimensions for splitting and concatenating star blocks -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*}

def starNumericDimension : Option ι → ℕ
  | none => D.dim
  | some _ => P.dim

def starNumericBlockEquiv (b : Option ι) :
    starBlockCoordinates P D b ≃ᵐ Coordinates (starNumericDimension P D b) := by
  cases b <;> exact MeasurableEquiv.refl _

def starNumericBlocksEquiv : ((b : Option ι) → starBlockCoordinates P D b) ≃ᵐ
    ((b : Option ι) → Coordinates (starNumericDimension P D b)) where
  toFun x b := starNumericBlockEquiv P D b (x b)
  invFun y b := (starNumericBlockEquiv P D b).symm (y b)
  left_inv x := funext (fun b => (starNumericBlockEquiv P D b).symm_apply_apply (x b))
  right_inv y := funext (fun b => (starNumericBlockEquiv P D b).apply_symm_apply (y b))
  measurable_toFun := measurable_pi_iff.mpr (fun b => (starNumericBlockEquiv P D b).measurable.comp (measurable_pi_apply b))
  measurable_invFun := measurable_pi_iff.mpr (fun b => (starNumericBlockEquiv P D b).symm.measurable.comp (measurable_pi_apply b))

variable [Fintype ι]

def starNumericBlockLaw (m : Option ℕ) (b : Option ι) : Measure (Coordinates (starNumericDimension P D b)) :=
  (realStarBlockLawFamily P D m b).map (starNumericBlockEquiv P D b)

instance starNumericBlockLaw_probability (m : Option ℕ) (b : Option ι) :
    IsProbabilityMeasure (starNumericBlockLaw P D m b) := by
  unfold starNumericBlockLaw
  exact (Measure.isProbabilityMeasure_map_iff (starNumericBlockEquiv P D b).measurable.aemeasurable).mpr inferInstance

theorem starNumericBlockLaw_none (m : Option ℕ) :
    starNumericBlockLaw P D m (none : Option ι) = D.coordinateLawFamily m := by
  change Measure.map id (D.coordinateLawFamily m) = D.coordinateLawFamily m
  exact Measure.map_id

theorem starNumericBlockLaw_some (m : Option ℕ) (j : ι) :
    starNumericBlockLaw P D m (some j) = P.coordinateLawFamily m := by
  change Measure.map id (P.coordinateLawFamily m) = P.coordinateLawFamily m
  exact Measure.map_id

theorem starNumericBlocks_measurePreserving (m : Option ℕ) :
    MeasurePreserving (starNumericBlocksEquiv P D (ι := ι))
      (Measure.pi (realStarBlockLawFamily P D m)) (Measure.pi (starNumericBlockLaw P D m)) := by
  refine ⟨(starNumericBlocksEquiv P D).measurable,?_⟩
  exact Measure.pi_map_pi (fun b => (starNumericBlockEquiv P D b).measurable.aemeasurable)

theorem starNumericDimension_pos (b : Option ι) : 0 < starNumericDimension P D b := by
  cases b with
  | none => exact D.dim_pos
  | some j => exact P.dim_pos

theorem starNumericDimension_le_four (b : Option ι) : starNumericDimension P D b ≤ 4 := by
  cases b with
  | none => exact D.dim_le_two.trans (by norm_num)
  | some j => exact P.dim_le_four

theorem density_bound_mono {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {A B : ℝ≥0} (h : μ ≤ (A:ℝ≥0∞) • ν) (hAB : A ≤ B) : μ ≤ (B:ℝ≥0∞) • ν := by
  intro E
  have hh : (A:ℝ≥0∞) ≤ (B:ℝ≥0∞) := by exact_mod_cast hAB
  have hmul : (A:ℝ≥0∞)*(ν E) ≤ (B:ℝ≥0∞)*(ν E) :=
    mul_le_mul hh le_rfl (by positivity) (by positivity)
  have hh2 : ((A:ℝ≥0∞) • ν) E ≤ ((B:ℝ≥0∞) • ν) E := by
    simpa only [Measure.smul_apply,smul_eq_mul] using hmul
  exact (h E).trans hh2

theorem starNumericBlockLaw_uniform_bounds :
    ∃ (B : ℝ≥0) (M : ℝ), 0 ≤ M ∧ ∀ {κ : Type} [Fintype κ] (m : Option ℕ) (b : Option κ),
      starNumericBlockLaw P D m b ≤ (B:ℝ≥0∞) • volume ∧
      MemLp (fun x : Coordinates (starNumericDimension P D b) => x) 2 (starNumericBlockLaw P D m b) ∧
      (∫ x : Coordinates (starNumericDimension P D b), ‖x‖^2 ∂(starNumericBlockLaw P D m b)) ≤ M := by
  obtain ⟨Bp,Mp,hMp,hDp,hMomP⟩ := P.coordinateLawFamily_uniform_bounds
  obtain ⟨Bd,Md,hMd,hDd,hMomD⟩ := D.coordinateLawFamily_uniform_bounds
  refine ⟨max Bp Bd,max Mp Md,hMp.trans (le_max_left _ _),?_⟩
  intro κ _ m b
  cases b with
  | none =>
    rw [starNumericBlockLaw_none]
    exact ⟨density_bound_mono (hDd m) (le_max_right _ _),D.coordinateLawFamily_memLp m,
      (hMomD m).trans (le_max_right _ _)⟩
  | some j =>
    rw [starNumericBlockLaw_some]
    exact ⟨density_bound_mono (hDp m) (le_max_left _ _),P.coordinateLawFamily_memLp m,
      (hMomP m).trans (le_max_left _ _)⟩

end EllipticLaw
