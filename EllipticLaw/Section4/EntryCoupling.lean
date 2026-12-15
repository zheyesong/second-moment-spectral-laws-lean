module

public import EllipticLaw.Section4.IndependentComplexSecondMoment

/-! # Coupled entry laws and their actual independent row samples -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

structure EntryCoupling (L M : CenteredUnitLaw) where
  law : Measure (ℂ × ℂ)
  probability : IsProbabilityMeasure law
  fst_law : law.map Prod.fst = L.law
  snd_law : law.map Prod.snd = M.law

attribute [instance] EntryCoupling.probability

variable {L M : CenteredUnitLaw}

theorem EntryCoupling.fst_measurePreserving (C : EntryCoupling L M) :
    MeasurePreserving Prod.fst C.law L.law := ⟨measurable_fst, C.fst_law⟩

theorem EntryCoupling.snd_measurePreserving (C : EntryCoupling L M) :
    MeasurePreserving Prod.snd C.law M.law := ⟨measurable_snd, C.snd_law⟩

theorem EntryCoupling.difference_memLp (C : EntryCoupling L M) :
    MemLp (fun p : ℂ × ℂ => p.1 - p.2) 2 C.law :=
  (L.memLp.comp_measurePreserving C.fst_measurePreserving).sub
    (M.memLp.comp_measurePreserving C.snd_measurePreserving)

theorem EntryCoupling.difference_centered (C : EntryCoupling L M) :
    (∫ p : ℂ × ℂ, p.1 - p.2 ∂C.law) = 0 := by
  have h₁ : MemLp (fun p : ℂ × ℂ => p.1) 2 C.law := L.memLp.comp_measurePreserving C.fst_measurePreserving
  have h₂ : MemLp (fun p : ℂ × ℂ => p.2) 2 C.law := M.memLp.comp_measurePreserving C.snd_measurePreserving
  have hμ₁ : (∫ p : ℂ × ℂ, p.1 ∂C.law) = 0 :=
    (integral_comp_measurePreserving C.fst_measurePreserving L.memLp.aestronglyMeasurable).trans L.centered
  have hμ₂ : (∫ p : ℂ × ℂ, p.2 ∂C.law) = 0 :=
    (integral_comp_measurePreserving C.snd_measurePreserving M.memLp.aestronglyMeasurable).trans M.centered
  rw [integral_sub (h₁.integrable (by norm_num)) (h₂.integrable (by norm_num)), hμ₁, hμ₂, sub_zero]

def EntryCoupling.meanSquare (C : EntryCoupling L M) : ℝ := ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ^ 2 ∂C.law

theorem EntryCoupling.meanSquare_nonneg (C : EntryCoupling L M) : 0 ≤ C.meanSquare :=
  integral_nonneg (fun _ => sq_nonneg _)

def coupledRowMeasure (C : EntryCoupling L M) (ι : Type*) [Fintype ι] : Measure (ι → ℂ × ℂ) :=
  Measure.pi (fun _ : ι => C.law)

instance coupledRowMeasure_probability (C : EntryCoupling L M) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (coupledRowMeasure C ι) := by unfold coupledRowMeasure; infer_instance

def coupledRowLeft {ι : Type*} (x : ι → ℂ × ℂ) : ι → ℂ := fun j => (x j).1
def coupledRowRight {ι : Type*} (x : ι → ℂ × ℂ) : ι → ℂ := fun j => (x j).2

theorem coupledRowLeft_measurePreserving {ι : Type*} [Fintype ι] (C : EntryCoupling L M) :
    MeasurePreserving (coupledRowLeft (ι := ι)) (coupledRowMeasure C ι) (rowMeasure L ι) :=
  measurePreserving_pi _ _ (fun _ => C.fst_measurePreserving)

theorem coupledRowRight_measurePreserving {ι : Type*} [Fintype ι] (C : EntryCoupling L M) :
    MeasurePreserving (coupledRowRight (ι := ι)) (coupledRowMeasure C ι) (rowMeasure M ι) :=
  measurePreserving_pi _ _ (fun _ => C.snd_measurePreserving)

theorem coupledRowDifference_secondMoment {ι : Type*} [Fintype ι]
    (C : EntryCoupling L M) (b : ι → ℂ) :
    (∫ x, ‖rowLinearForm b (coupledRowLeft x) - rowLinearForm b (coupledRowRight x)‖ ^ 2
      ∂(coupledRowMeasure C ι)) = (∑ j, ‖b j‖ ^ 2) * C.meanSquare := by
  have he (x : ι → ℂ × ℂ) : rowLinearForm b (coupledRowLeft x) - rowLinearForm b (coupledRowRight x) =
      ∑ j, b j * ((x j).1 - (x j).2) := by
    simp only [rowLinearForm, coupledRowLeft, coupledRowRight, mul_sub, Finset.sum_sub_distrib]
  simp_rw [he]
  exact independent_copy_linear_secondMoment C.law C.difference_memLp (by fun_prop) C.difference_centered b

end EllipticLaw.Section4
