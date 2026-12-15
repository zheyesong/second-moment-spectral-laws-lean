module

public import EllipticLaw.Appendix.StarBlockMeasure

/-! # Product measures: selecting two distinct independent coordinates -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

theorem integral_comp_measurePreserving {Ω Ξ F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    {g : Ξ → F} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hgm : AEStronglyMeasurable g (Measure.map f μ) := by rw [hf.map_eq]; exact hg
  rw [← integral_map hf.measurable.aemeasurable hgm, hf.map_eq]

variable {ι : Type*} [Fintype ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurePreserving_two_evaluations (i j : ι) (hij : i ≠ j) :
    MeasurePreserving (fun x : (k : ι) → E k => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  have hind := (iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  have hm := hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  simpa only [(measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq] using hm

theorem starMeasure_diagonal_map (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι] :
    MeasurePreserving Prod.fst (starMeasure P D ι) D.law := measurePreserving_fst

theorem starMeasure_pair_map (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι] (j : ι) :
    MeasurePreserving (fun ω : StarCoordinates P D ι => ω.2 j) (starMeasure P D ι) P.law :=
  (measurePreserving_eval (fun _ : ι => P.law) j).comp measurePreserving_snd

theorem starMeasure_cross_map (P : PairLaw) (D : DiagonalLaw) (ι : Type*) [Fintype ι]
    (j k : ι) (hjk : j ≠ k) :
    MeasurePreserving (fun ω : StarCoordinates P D ι => (ω.2 j, ω.2 k))
      (starMeasure P D ι) (P.law.prod P.law) :=
  (measurePreserving_two_evaluations (fun _ : ι => P.law) j k hjk).comp measurePreserving_snd

end EllipticLaw
