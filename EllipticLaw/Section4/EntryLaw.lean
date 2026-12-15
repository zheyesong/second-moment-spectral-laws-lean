module

public import EllipticLaw.Appendix.PairMoments

/-! # Section 4: independent-entry laws, including singular Dini laws

There is no bounded-density assumption here. The Dini condition is imposed
on the planar concentration function exactly as in (1.1).
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def concentrationFunction (μ : Measure ℂ) (t : ℝ) : ℝ :=
  ⨆ w : ℂ, μ.real {z | ‖z - w‖ ≤ t}

theorem concentrationFunction_le_one (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ) :
    concentrationFunction μ t ≤ 1 := by
  apply ciSup_le
  intro w
  simpa only [probReal_univ] using measureReal_mono (μ := μ)
    (Set.subset_univ {z | ‖z - w‖ ≤ t})

theorem concentrationFunction_bddAbove (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ) :
    BddAbove (Set.range (fun w : ℂ => μ.real {z | ‖z - w‖ ≤ t})) :=
  ⟨1, by
    rintro _ ⟨w, rfl⟩
    simpa only [probReal_univ] using measureReal_mono (μ := μ)
      (Set.subset_univ {z | ‖z - w‖ ≤ t})⟩

theorem probability_le_concentrationFunction (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (t : ℝ) (w : ℂ) : μ.real {z | ‖z - w‖ ≤ t} ≤ concentrationFunction μ t := by
  have hb : BddAbove (Set.range (fun w : ℂ => μ.real {z | ‖z - w‖ ≤ t})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    simpa only [probReal_univ] using measureReal_mono (μ := μ)
      (Set.subset_univ {z | ‖z - a‖ ≤ t})
  exact le_ciSup hb w

theorem concentrationFunction_nonneg (μ : Measure ℂ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ concentrationFunction μ t :=
  (by positivity : 0 ≤ μ.real {z | ‖z - (0 : ℂ)‖ ≤ t}).trans
    (probability_le_concentrationFunction μ t 0)

theorem concentrationFunction_monotone (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Monotone (concentrationFunction μ) := by
  intro s t hst
  apply ciSup_le
  intro w
  exact (measureReal_mono (fun _ hz => hz.trans hst)).trans
    (probability_le_concentrationFunction μ t w)

def HasDiniSmallBall (μ : Measure ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => concentrationFunction μ t / t) (Set.Ioo 0 1)

/-- Centering and the actual finite unit second moment, without a density hypothesis. -/
structure CenteredUnitLaw where
  law : Measure ℂ
  probability : IsProbabilityMeasure law
  memLp : MemLp (fun z : ℂ => z) 2 law
  centered : (∫ z, z ∂law) = 0
  variance : (∫ z, ‖z‖ ^ 2 ∂law) = 1

attribute [instance] CenteredUnitLaw.probability

/-- The independent-entry hypothesis (1.1). -/
structure EntryLaw extends CenteredUnitLaw where
  dini : HasDiniSmallBall law

instance entryLaw_probability (L : EntryLaw) : IsProbabilityMeasure L.law :=
  L.toCenteredUnitLaw.probability

theorem CenteredUnitLaw.integrable (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => z) L.law := L.memLp.integrable (by norm_num)

theorem CenteredUnitLaw.square_integrable (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) L.law := (memLp_two_iff_integrable_sq_norm L.memLp.aestronglyMeasurable).mp L.memLp

abbrev SampleSpace (ι : Type*) := ι → ι → ℂ

def rowMeasure (L : CenteredUnitLaw) (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi (fun _ : ι => L.law)

instance rowMeasure_probability (L : CenteredUnitLaw) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (rowMeasure L ι) := by unfold rowMeasure; infer_instance

def sampleMeasure (L : CenteredUnitLaw) (ι : Type*) [Fintype ι] : Measure (SampleSpace ι) :=
  Measure.pi (fun _ : ι => rowMeasure L ι)

instance sampleMeasure_probability (L : CenteredUnitLaw) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (sampleMeasure L ι) := by unfold sampleMeasure; infer_instance

def randomMatrix {ι : Type*} (S : Profile ι) (x : SampleSpace ι) : Matrix ι ι ℂ :=
  fun i j => (Real.sqrt (S i j) : ℂ) * x i j

def shiftedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) (X : Matrix ι ι ℂ) (z : ℂ) :
    Matrix ι ι ℂ := Matrix.scalar ι z - Matrix.diagonal a - X

def diagonalActivity {ι : Type*} (a : ι → ℂ) (z : ℂ) (i : ι) : ℝ := ‖z - a i‖ ^ 2

theorem diagonalActivity_nonneg {ι : Type*} (a : ι → ℂ) (z : ℂ) (i : ι) :
    0 ≤ diagonalActivity a z i := sq_nonneg _

end EllipticLaw.Section4
