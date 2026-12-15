module

public import EllipticLaw.Section4.FiniteFourthExpansion
public import EllipticLaw.Section4.FourPermutationProducts
public import EllipticLaw.Section4.AffineEntryFourthControls

/-! # Direct fourth-moment domination by the weighted component expectation

No auxiliary symmetric real reference law is constructed. Scalar mixed
moments and the injection of surviving quadruples suffice.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def independentPhaseValue (w : PermutationPhases ι) (e : ι → ι → ℂ → ℂ) (x : SampleSpace ι) : ℂ :=
  phaseSum w.coeff (fun i j => e i j (x i j))

theorem independentPhaseValue_fourth_bound
    {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
    (w : PermutationPhases ι) {e : ι → ι → ℂ → ℂ} {V k : Profile ι}
    (H : ∀ i, RowFourthControls (μ i) (e i) i (V i) (k i)) (hZ : 0 < Matrix.permanent V) :
    Integrable (fun x => ‖independentPhaseValue w e x‖ ^ 4) (Measure.pi (fun i => Measure.pi (μ i))) ∧
      (∫ x, ‖independentPhaseValue w e x‖ ^ 4 ∂Measure.pi (fun i => Measure.pi (μ i))) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V (fun i => (H i).variance_nonneg) hZ k := by
  have hh := finite_sum_fourth_integrable_bound (Measure.pi (fun i => Measure.pi (μ i)))
    w.coeff (entryPermutationProduct e) w.unit_modulus (fourPermutationValue_integrable H)
  have he : independentPhaseValue w e = fun x => ∑ σ, w.coeff σ * entryPermutationProduct e σ x := rfl
  rw [he]
  exact ⟨hh.1, hh.2.trans (sum_fourPermutationValue_integral_norm_bound H hZ)⟩

theorem affinePhase_fourth_bound (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (w : PermutationPhases ι) (S : Profile ι) (b : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (hb : ∀ i, b i ≠ 0) :
    let q := fun i => ‖b i‖ ^ 2
    let V := activityMatrix S q
    let k := referenceFourthProfile S q (∫ u, ‖u‖ ^ 4 ∂L.law)
    let hV := activityMatrix_nonneg S q hS (fun i => sq_nonneg _)
    let hZ := activity_permanent_pos S q hS (fun i => sq_pos_of_pos (norm_pos_iff.mpr (hb i)))
    (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V hV hZ k := by
  intro q V k hV hZ
  exact (independentPhaseValue_fourth_bound w (affineEntryFamily_fourth_controls L hR hThird S b hS hb) hZ).2

end EllipticLaw.Section4
