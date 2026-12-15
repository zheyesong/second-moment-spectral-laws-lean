module

public import EllipticLaw.Appendix.CubeProductMeasure
public import EllipticLaw.Appendix.UniformCubeProduct

/-! # Compact product coordinates for uniform cubes of arbitrary positive radius -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev RadiusIntervalCoordinate (R : ℝ) := Set.Icc (-R) R

instance radiusIntervalCoordinate_inhabited (R : ℝ) [Fact (0 < R)] : Inhabited (RadiusIntervalCoordinate R) :=
  ⟨⟨0, by have hR : 0 < R := Fact.out; constructor <;> linarith⟩⟩

def radiusIntervalProbability (R : ℝ) : Measure (RadiusIntervalCoordinate R) :=
  Measure.comap Subtype.val (uniformInterval R)

theorem radiusIntervalProbability_map (R : ℝ) :
    MeasurePreserving (Subtype.val : RadiusIntervalCoordinate R → ℝ) (radiusIntervalProbability R)
      (uniformInterval R) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [radiusIntervalProbability, map_comap_subtype_coe measurableSet_Icc]
  exact Measure.restrict_eq_self_of_ae_mem (ProbabilityTheory.ae_cond_mem measurableSet_Icc)

instance radiusIntervalProbability_probability (R : ℝ) [Fact (0 < R)] :
    IsProbabilityMeasure (radiusIntervalProbability R) := by
  have hp : IsProbabilityMeasure (uniformInterval R) := uniformInterval_probability Fact.out
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
  rw [(radiusIntervalProbability_map R).map_eq]
  exact hp

abbrev RadiusCubeSample (R : ℝ) (n : ℕ) := Fin n → RadiusIntervalCoordinate R

def radiusCubeProbability (R : ℝ) (n : ℕ) : Measure (RadiusCubeSample R n) :=
  Measure.pi (fun _ : Fin n => radiusIntervalProbability R)

instance radiusCubeProbability_probability (R : ℝ) [Fact (0 < R)] (n : ℕ) :
    IsProbabilityMeasure (radiusCubeProbability R n) := by unfold radiusCubeProbability; infer_instance

def radiusCubeReal {R : ℝ} {n : ℕ} (x : RadiusCubeSample R n) : Fin n → ℝ := fun i => (x i : ℝ)

theorem radiusCubeReal_continuous (R : ℝ) (n : ℕ) : Continuous (radiusCubeReal (R := R) (n := n)) := by
  unfold radiusCubeReal
  fun_prop

def radiusCubeSplit (R : ℝ) (n : ℕ) :
    RadiusCubeSample R (n + 1) ≃ᵐ (RadiusIntervalCoordinate R × RadiusCubeSample R n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => RadiusIntervalCoordinate R) 0

theorem radiusCubeSplit_measurePreserving (R : ℝ) [Fact (0 < R)] (n : ℕ) :
    MeasurePreserving (radiusCubeSplit R n) (radiusCubeProbability R (n + 1))
      ((radiusIntervalProbability R).prod (radiusCubeProbability R n)) := measurePreserving_piFinSuccAbove _ 0

theorem radiusCubeSplit_symm (R : ℝ) (n : ℕ) (p : RadiusIntervalCoordinate R × RadiusCubeSample R n) :
    (radiusCubeSplit R n).symm p = Fin.cons p.1 p.2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [radiusCubeSplit, MeasurableEquiv.piFinSuccAbove]

theorem radiusCubeReal_cons {R : ℝ} {n : ℕ} (t : RadiusIntervalCoordinate R) (x : RadiusCubeSample R n) :
    radiusCubeReal (Fin.cons t x) = Fin.cons (t : ℝ) (radiusCubeReal x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem radiusInterval_logSobolev (R : ℝ) [Fact (0 < R)] {f g : ℝ → ℝ} (hg : Continuous g)
    (hderiv : ∀ t, HasDerivAt f (g t) t) :
    functionalEntropy (radiusIntervalProbability R) (fun x => f (x : ℝ) ^ 2) ≤
      (16 * R ^ 2) * ∫ x, g (x : ℝ) ^ 2 ∂radiusIntervalProbability R := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have h1 := functionalEntropy_comp_measurePreserving (radiusIntervalProbability_map R) (hf.pow 2).measurable
  have h2 := integral_comp_measurePreserving (radiusIntervalProbability_map R) (hg.pow 2).measurable.aestronglyMeasurable
  simp only [Pi.pow_apply] at h1 h2
  rw [h1, h2]
  have hR : 0 < R := Fact.out
  have hh := (uniformBoundedInterval_logSobolev (A := -R) (B := R) (by linarith) hg hderiv).2
  have he : 4 * (R - -R) ^ 2 = 16 * R ^ 2 := by ring
  rw [he] at hh
  exact hh

def radiusCubeCoordinates {R : ℝ} {n : ℕ} (x : RadiusCubeSample R n) : Coordinates n :=
  WithLp.toLp 2 (radiusCubeReal x)

theorem radiusCubeCoordinates_measurePreserving (R : ℝ) [Fact (0 < R)] (n : ℕ) :
    MeasurePreserving (radiusCubeCoordinates (R := R) (n := n)) (radiusCubeProbability R n) (uniformCube n R) := by
  have hR : 0 < R := Fact.out
  have hp : IsProbabilityMeasure (uniformInterval R) := uniformInterval_probability hR
  have hreal : MeasurePreserving (radiusCubeReal (R := R) (n := n)) (radiusCubeProbability R n)
      (Measure.pi (fun _ : Fin n => uniformInterval R)) :=
    measurePreserving_pi _ _ (fun _ => radiusIntervalProbability_map R)
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hof : MeasurePreserving e.symm (uniformCube n R) (Measure.pi (fun _ : Fin n => uniformInterval R)) :=
    ⟨(PiLp.volume_preserving_ofLp (Fin n)).measurable, uniformCube_ofLp_map n hR⟩
  exact (MeasurePreserving.symm e.symm hof).comp hreal

end EllipticLaw
