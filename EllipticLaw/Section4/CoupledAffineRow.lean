module

public import EllipticLaw.Section4.EntryCoupling
public import EllipticLaw.Section4.TranslatedDiniLaw
public import EllipticLaw.Section4.DiniLogTransport
public import EllipticLaw.Section4.UniformRowDiniEnvelope

/-! # The actual one-row logarithmic replacement bound -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def coupledAffineRowLeft {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) (x : ι → ℂ × ℂ) : ℂ :=
  a + rowLinearForm b (coupledRowLeft x)

def coupledAffineRowRight {ι : Type*} [Fintype ι] (b : ι → ℂ) (a : ℂ) (x : ι → ℂ × ℂ) : ℂ :=
  a + rowLinearForm b (coupledRowRight x)

variable {L M : CenteredUnitLaw} {ι : Type*} [Fintype ι]

theorem coupledAffineRowLeft_measurable (b : ι → ℂ) (a : ℂ) : Measurable (coupledAffineRowLeft b a) := by
  unfold coupledAffineRowLeft rowLinearForm coupledRowLeft
  fun_prop

theorem coupledAffineRowRight_measurable (b : ι → ℂ) (a : ℂ) : Measurable (coupledAffineRowRight b a) := by
  unfold coupledAffineRowRight rowLinearForm coupledRowRight
  fun_prop

theorem coupledAffineRowLeft_memLp (C : EntryCoupling L M) (b : ι → ℂ) (a : ℂ) :
    MemLp (coupledAffineRowLeft b a) 2 (coupledRowMeasure C ι) :=
  (memLp_const a).add ((rowLinearForm_memLp L b).comp_measurePreserving (coupledRowLeft_measurePreserving C))

theorem coupledAffineRowRight_memLp (C : EntryCoupling L M) (b : ι → ℂ) (a : ℂ) :
    MemLp (coupledAffineRowRight b a) 2 (coupledRowMeasure C ι) :=
  (memLp_const a).add ((rowLinearForm_memLp M b).comp_measurePreserving (coupledRowRight_measurePreserving C))

theorem coupledAffineRowLeft_law (C : EntryCoupling L M) (b : ι → ℂ) (a : ℂ) :
    (coupledRowMeasure C ι).map (coupledAffineRowLeft b a) = (rowLinearLaw L b).map (fun z => a + z) := by
  have hF : Measurable (fun y : ι → ℂ => a + rowLinearForm b y) :=
    measurable_const.add (rowLinearForm_measurable b)
  change (coupledRowMeasure C ι).map ((fun y : ι → ℂ => a + rowLinearForm b y) ∘ coupledRowLeft) = _
  rw [← Measure.map_map hF (coupledRowLeft_measurePreserving C).measurable,
    (coupledRowLeft_measurePreserving C).map_eq, rowLinearLaw,
    Measure.map_map (by fun_prop) (rowLinearForm_measurable b)]
  rfl

theorem coupledAffineRowRight_law (C : EntryCoupling L M) (b : ι → ℂ) (a : ℂ) :
    (coupledRowMeasure C ι).map (coupledAffineRowRight b a) = (rowLinearLaw M b).map (fun z => a + z) := by
  have hF : Measurable (fun y : ι → ℂ => a + rowLinearForm b y) :=
    measurable_const.add (rowLinearForm_measurable b)
  change (coupledRowMeasure C ι).map ((fun y : ι → ℂ => a + rowLinearForm b y) ∘ coupledRowRight) = _
  rw [← Measure.map_map hF (coupledRowRight_measurePreserving C).measurable,
    (coupledRowRight_measurePreserving C).map_eq, rowLinearLaw,
    Measure.map_map (by fun_prop) (rowLinearForm_measurable b)]
  rfl

theorem coupledAffineRowDifference_secondMoment (C : EntryCoupling L M) (b : ι → ℂ) (a : ℂ) :
    (∫ x, ‖coupledAffineRowLeft b a x - coupledAffineRowRight b a x‖ ^ 2 ∂(coupledRowMeasure C ι)) =
      (∑ j, ‖b j‖ ^ 2) * C.meanSquare := by
  have he (x : ι → ℂ × ℂ) : coupledAffineRowLeft b a x - coupledAffineRowRight b a x =
      rowLinearForm b (coupledRowLeft x) - rowLinearForm b (coupledRowRight x) := by
    unfold coupledAffineRowLeft coupledAffineRowRight
    ring
  simp_rw [he]
  exact coupledRowDifference_secondMoment C b

theorem coupled_normalized_affine_row_log_transport (C : EntryCoupling L M)
    (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2) (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1)
    (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|)
      (coupledRowMeasure C ι) ∧
      (∫ x, |Real.log ‖coupledAffineRowLeft b a x‖ - Real.log ‖coupledAffineRowRight b a x‖|
        ∂(coupledRowMeasure C ι)) ≤
        linearDiniEnvelope L.law (linearDiniConstant r₀) δ +
          linearDiniEnvelope M.law (linearDiniConstant r₀) δ + Real.sqrt C.meanSquare / δ := by
  have hD₁ := hasDiniSmallBall_map_add_const (rowLinearLaw L b) a
    (rowLinear_hasDiniSmallBall L hDL hr₀ hQL b hb)
  have hD₂ := hasDiniSmallBall_map_add_const (rowLinearLaw M b) a
    (rowLinear_hasDiniSmallBall M hDM hr₀ hQM b hb)
  rw [← coupledAffineRowLeft_law C b a] at hD₁
  rw [← coupledAffineRowRight_law C b a] at hD₂
  have hh := dini_log_transport_cutoff_bound (coupledRowMeasure C ι)
    (coupledAffineRowLeft_measurable b a) (coupledAffineRowRight_measurable b a)
    (coupledAffineRowLeft_memLp C b a) (coupledAffineRowRight_memLp C b a) hD₁ hD₂ hδ hδ1
  rw [coupledAffineRowLeft_law, coupledAffineRowRight_law, diniEnvelope_map_add_const,
    diniEnvelope_map_add_const, coupledAffineRowDifference_secondMoment, hb, one_mul] at hh
  refine ⟨hh.1, ?_⟩
  have h₁ := rowLinear_diniEnvelope_bound L hDL hr₀ hQL b hb hδ.le hδ1
  have h₂ := rowLinear_diniEnvelope_bound M hDM hr₀ hQM b hb hδ.le hδ1
  unfold linearDiniEnvelope
  linarith [hh.2]

end EllipticLaw.Section4
