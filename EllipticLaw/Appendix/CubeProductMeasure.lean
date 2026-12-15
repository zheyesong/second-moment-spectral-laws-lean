module

public import EllipticLaw.Appendix.IntervalEntropyEnergy
public import EllipticLaw.Appendix.ConditionalEntropyBounds
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Compact product coordinates for the uniform cube log-Sobolev inequality -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev UnitIntervalCoordinate := Set.Icc (-1 : ℝ) 1

instance unitIntervalCoordinate_inhabited : Inhabited UnitIntervalCoordinate :=
  ⟨⟨0, by constructor <;> norm_num⟩⟩

def unitIntervalProbability : Measure UnitIntervalCoordinate :=
  Measure.comap Subtype.val (uniformBoundedInterval (-1) 1)

theorem unitIntervalProbability_map :
    MeasurePreserving (Subtype.val : UnitIntervalCoordinate → ℝ) unitIntervalProbability
      (uniformBoundedInterval (-1) 1) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [unitIntervalProbability, map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem (ProbabilityTheory.ae_cond_mem measurableSet_Icc)

instance unitIntervalProbability_probability : IsProbabilityMeasure unitIntervalProbability := by
  have hp : IsProbabilityMeasure (uniformBoundedInterval (-1) 1) := uniformBoundedInterval_probability (by norm_num)
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
  rw [unitIntervalProbability_map.map_eq]
  exact hp

abbrev UnitCubeSample (n : ℕ) := Fin n → UnitIntervalCoordinate

def unitCubeProbability (n : ℕ) : Measure (UnitCubeSample n) :=
  Measure.pi (fun _ : Fin n => unitIntervalProbability)

instance unitCubeProbability_probability (n : ℕ) : IsProbabilityMeasure (unitCubeProbability n) := by
  unfold unitCubeProbability
  infer_instance

def unitCubeReal {n : ℕ} (x : UnitCubeSample n) : Fin n → ℝ := fun i => (x i : ℝ)

theorem unitCubeReal_continuous (n : ℕ) : Continuous (unitCubeReal (n := n)) := by
  unfold unitCubeReal
  fun_prop

def unitCubeSplit (n : ℕ) : UnitCubeSample (n + 1) ≃ᵐ (UnitIntervalCoordinate × UnitCubeSample n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitIntervalCoordinate) 0

theorem unitCubeSplit_measurePreserving (n : ℕ) :
    MeasurePreserving (unitCubeSplit n) (unitCubeProbability (n + 1))
      (unitIntervalProbability.prod (unitCubeProbability n)) := measurePreserving_piFinSuccAbove _ 0

theorem unitCubeSplit_symm (n : ℕ) (p : UnitIntervalCoordinate × UnitCubeSample n) :
    (unitCubeSplit n).symm p = Fin.cons p.1 p.2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [unitCubeSplit, MeasurableEquiv.piFinSuccAbove]

theorem unitCubeReal_cons {n : ℕ} (t : UnitIntervalCoordinate) (x : UnitCubeSample n) :
    unitCubeReal (Fin.cons t x) = Fin.cons (t : ℝ) (unitCubeReal x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem continuous_compact_real_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {f : Ω → ℝ} (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  let F : C(Ω, ℝ) := ⟨f, hf⟩
  refine ⟨‖F‖, norm_nonneg _, fun x => ?_⟩
  have hh := F.norm_coe_le_norm x
  change ‖f x‖ ≤ ‖F‖ at hh
  simpa only [Real.norm_eq_abs] using hh

theorem continuous_compact_real_integrable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨B, _, hB⟩ := continuous_compact_real_bound hf
  exact bounded_measurable_real_integrable μ hf.measurable hB

theorem functionalEntropy_comp_measurePreserving {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) {g : Ξ → ℝ} (hg : Measurable g) :
    functionalEntropy μ (fun x => g (T x)) = functionalEntropy ν g := by
  have h1 := integral_comp_measurePreserving hT (hg.mul hg.log).aestronglyMeasurable
  have h2 := integral_comp_measurePreserving hT hg.aestronglyMeasurable
  unfold functionalEntropy
  simp only [Pi.mul_apply] at h1 ⊢
  rw [h1, h2]

theorem unitInterval_logSobolev {f g : ℝ → ℝ} (hg : Continuous g)
    (hderiv : ∀ t, HasDerivAt f (g t) t) :
    functionalEntropy unitIntervalProbability (fun x => f (x : ℝ) ^ 2) ≤
      16 * ∫ x, g (x : ℝ) ^ 2 ∂unitIntervalProbability := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have h1 := functionalEntropy_comp_measurePreserving unitIntervalProbability_map (hf.pow 2).measurable
  have h2 := integral_comp_measurePreserving unitIntervalProbability_map (hg.pow 2).measurable.aestronglyMeasurable
  simp only [Pi.pow_apply] at h1 h2
  rw [h1, h2]
  have hh := (uniformBoundedInterval_logSobolev (A := -1) (B := 1) (by norm_num) hg hderiv).2
  norm_num only [show 4 * ((1 : ℝ) - -1) ^ 2 = 16 by norm_num] at hh
  exact hh

end EllipticLaw
