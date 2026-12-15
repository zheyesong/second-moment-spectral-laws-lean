module

public import EllipticLaw.Section4.PhaseMomentFunctions
public import EllipticLaw.Section4.PhaseRescaling

/-! # Exact relative-moment rescaling with the diagonal offsets included -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rescaledOffset (r c : ι → ℝ) (b : ι → ℂ) (i : ι) : ℂ :=
  (Real.exp (-(r i + c i) / 2) : ℂ) * b i

theorem rescaledOffset_norm_square (r c : ι → ℝ) (b : ι → ℂ) (i : ι) :
    ‖rescaledOffset r c b i‖ ^ 2 = Real.exp (-(r i + c i)) * ‖b i‖ ^ 2 := by
  unfold rescaledOffset
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(r i + c i) / 2) ^ 2 = Real.exp (-(r i + c i)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [he]

theorem scaleMatrix_affineEntryFamily (S : Profile ι) (b : ι → ℂ) (r c : ι → ℝ) (x : SampleSpace ι) :
    scaleMatrix (fun i j => affineEntryFamily S b i j (x i j)) r c =
      (fun i j => affineEntryFamily (rescaleProfile S r c) (rescaledOffset r c b) i j (x i j)) := by
  ext i j
  have hY := congrArg (fun Y : Matrix ι ι ℂ => Y i j) (randomMatrix_rescaleProfile S r c x)
  change (Real.sqrt (rescaleProfile S r c i j) : ℂ) * x i j =
    (Real.exp (-(r i + c j) / 2) : ℂ) * ((Real.sqrt (S i j) : ℂ) * x i j) at hY
  simp only [scaleMatrix, affineEntryFamily, neg_mul]
  by_cases hji : j = i
  · subst j
    simp only [ite_true, rescaledOffset]
    rw [hY]
    ring
  · simp only [if_neg hji, zero_add]
    rw [hY]
    ring

theorem affinePhase_momentRatio_rescaling (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (b : ι → ℂ) (hS : ∀ i j, 0 ≤ S i j) (r c : ι → ℝ) :
    momentRatio (Fintype.card ι) (Matrix.permanent (activityMatrix S (fun i => ‖b i‖ ^ 2)))
      (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι) =
    momentRatio (Fintype.card ι)
      (Matrix.permanent (activityMatrix (rescaleProfile S r c) (fun i => ‖rescaledOffset r c b i‖ ^ 2)))
      (∫ x, ‖independentPhaseValue w (affineEntryFamily (rescaleProfile S r c) (rescaledOffset r c b)) x‖ ^ 4
        ∂sampleMeasure L ι) := by
  have hh := phase_momentRatio_rescaling_invariant (sampleMeasure L ι)
    (fun x i j => affineEntryFamily S b i j (x i j)) w.coeff r c (Fintype.card ι)
  simp_rw [scaleMatrix_affineEntryFamily] at hh
  change momentRatio (Fintype.card ι)
      (∫ x, ‖independentPhaseValue w (affineEntryFamily (rescaleProfile S r c) (rescaledOffset r c b)) x‖ ^ 2 ∂sampleMeasure L ι)
      (∫ x, ‖independentPhaseValue w (affineEntryFamily (rescaleProfile S r c) (rescaledOffset r c b)) x‖ ^ 4 ∂sampleMeasure L ι) =
    momentRatio (Fintype.card ι) (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 2 ∂sampleMeasure L ι)
      (∫ x, ‖independentPhaseValue w (affineEntryFamily S b) x‖ ^ 4 ∂sampleMeasure L ι) at hh
  rw [affinePhase_secondMoment L w S b hS,
    affinePhase_secondMoment L w (rescaleProfile S r c) (rescaledOffset r c b) (rescaleProfile_nonneg S hS r c)] at hh
  exact hh.symm

theorem phaseRelativeFourthMoment_rescaling (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (a : ι → ℂ) (z : ℂ) (hS : ∀ i j, 0 ≤ S i j) (r c : ι → ℝ) :
    phaseRelativeFourthMoment L w S a z =
    momentRatio (Fintype.card ι)
      (Matrix.permanent (activityMatrix (rescaleProfile S r c) (fun i => ‖rescaledOffset r c (fun i => z - a i) i‖ ^ 2)))
      (∫ x, ‖independentPhaseValue w
        (affineEntryFamily (rescaleProfile S r c) (rescaledOffset r c (fun i => z - a i))) x‖ ^ 4 ∂sampleMeasure L ι) := by
  have hh := affinePhase_momentRatio_rescaling L w S (fun i => z - a i) hS r c
  simp_rw [← randomPolynomialValue_eq_affinePhase] at hh
  exact hh

end EllipticLaw.Section4
