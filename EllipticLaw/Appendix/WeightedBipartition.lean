module

public import EllipticLaw.Appendix.BernoulliSubsets
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # A bipartition retaining at least half the total squared cross coefficient energy -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def edgeCrosses (J : Finset ι) (e : OrderedEdge ι) : Prop :=
  (e.1.1 ∈ J ∧ e.1.2 ∉ J) ∨ (e.1.1 ∉ J ∧ e.1.2 ∈ J)

instance edgeCrosses_decidable (J : Finset ι) (e : OrderedEdge ι) : Decidable (edgeCrosses J e) := by
  unfold edgeCrosses
  infer_instance

def cutIndicator (b c : Bool) : ℝ := if b = c then 0 else 1

def sampledCutWeight (w : OrderedEdge ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∑ e, w e*cutIndicator (ω e.1.1) (ω e.1.2)

def halfSamplingParameter : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

theorem integral_cutIndicator {i j : ι} (hij : i ≠ j) :
    (∫ ω : ι → Bool, cutIndicator (ω i) (ω j) ∂subsetSamplingMeasure halfSamplingParameter) = 1/2 := by
  let ν : ι → Measure Bool := fun _ => bernoulliMeasure true false halfSamplingParameter
  have hp := measurePreserving_two_evaluations ν i j hij
  have hMeas : Measurable (fun p : Bool × Bool => cutIndicator p.1 p.2) := measurable_of_finite _
  have hh := integral_comp_measurePreserving hp hMeas.aestronglyMeasurable
  change (∫ ω : ι → Bool, cutIndicator (ω i) (ω j) ∂subsetSamplingMeasure halfSamplingParameter) =
    ∫ p : Bool × Bool, cutIndicator p.1 p.2 ∂((ν i).prod (ν j)) at hh
  rw [hh]
  have hi : Integrable (fun p : Bool × Bool => cutIndicator p.1 p.2) ((ν i).prod (ν j)) :=
    (MemLp.of_discrete (p := 1)).integrable (by norm_num)
  rw [integral_prod _ hi]
  simp [ν,integral_bernoulliMeasure,cutIndicator,halfSamplingParameter,smul_eq_mul] <;> norm_num

theorem integral_sampledCutWeight (w : OrderedEdge ι → ℝ) :
    (∫ ω : ι → Bool, sampledCutWeight w ω ∂subsetSamplingMeasure halfSamplingParameter) =
      (1/2:ℝ)*∑ e, w e := by
  unfold sampledCutWeight
  rw [integral_finsetSum]
  · calc
      _ = ∑ e, w e*(1/2:ℝ) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [integral_const_mul,integral_cutIndicator (ne_of_lt e.2)]
      _ = _ := by rw [← Finset.sum_mul]; ring
  · intro e _
    exact (MemLp.of_discrete (p := 1)).integrable (by norm_num)

theorem exists_weighted_bipartition (w : OrderedEdge ι → ℝ) :
    ∃ J : Finset ι, (1/2:ℝ)*(∑ e, w e) ≤ ∑ e, if edgeCrosses J e then w e else 0 := by
  classical
  obtain ⟨ω,hω,hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    (sampledCutWeight w) Finset.univ_nonempty
  have hi : Integrable (sampledCutWeight w) (subsetSamplingMeasure halfSamplingParameter) :=
    (MemLp.of_discrete (p := 1)).integrable (by norm_num)
  have hh := integral_mono hi (integrable_const (sampledCutWeight w ω))
    (fun x => hMax x (Finset.mem_univ _))
  rw [integral_sampledCutWeight,integral_const] at hh
  simp only [probReal_univ,one_smul] at hh
  refine ⟨sampledSubset ω,?_⟩
  have he : sampledCutWeight w ω = ∑ e, if edgeCrosses (sampledSubset ω) e then w e else 0 := by
    unfold sampledCutWeight
    apply Finset.sum_congr rfl
    intro e _
    cases hi : ω e.1.1 <;> cases hj : ω e.1.2 <;>
      simp [cutIndicator,edgeCrosses,sampledSubset,hi,hj]
  rwa [he] at hh

end EllipticLaw
