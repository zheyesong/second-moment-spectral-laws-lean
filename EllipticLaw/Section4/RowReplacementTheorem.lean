module

public import EllipticLaw.Section4.RowAffineForms
public import EllipticLaw.Appendix.ProductCouplingTransport

/-! # Replacing every row of an arbitrary row-affine complex polynomial -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {L M : CenteredUnitLaw}

def EntryCoupling.replacementBound (C : EntryCoupling L M) (r₀ δ : ℝ) : ℝ :=
  linearDiniEnvelope L.law (linearDiniConstant r₀) δ +
    linearDiniEnvelope M.law (linearDiniConstant r₀) δ + Real.sqrt C.meanSquare / δ

def coupledRowsMeasure (C : EntryCoupling L M) (n : ℕ) (ι : Type*) [Fintype ι] :
    Measure (Fin n → ι → ℂ × ℂ) := Measure.pi (fun _ : Fin n => coupledRowMeasure C ι)

instance coupledRowsMeasure_probability (C : EntryCoupling L M) (n : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (coupledRowsMeasure C n ι) := by unfold coupledRowsMeasure; infer_instance

def coupledRowsLeft {n : ℕ} {ι : Type*} (x : Fin n → ι → ℂ × ℂ) : Fin n → ι → ℂ :=
  fun i => coupledRowLeft (x i)

def coupledRowsRight {n : ℕ} {ι : Type*} (x : Fin n → ι → ℂ × ℂ) : Fin n → ι → ℂ :=
  fun i => coupledRowRight (x i)

theorem coupledRowsLeft_measurePreserving {n : ℕ} {ι : Type*} [Fintype ι]
    (C : EntryCoupling L M) : MeasurePreserving (coupledRowsLeft (n := n) (ι := ι))
      (coupledRowsMeasure C n ι) (Measure.pi (fun _ : Fin n => rowMeasure L ι)) :=
  measurePreserving_pi _ _ (fun _ => coupledRowLeft_measurePreserving C)

theorem coupledRowsRight_measurePreserving {n : ℕ} {ι : Type*} [Fintype ι]
    (C : EntryCoupling L M) : MeasurePreserving (coupledRowsRight (n := n) (ι := ι))
      (coupledRowsMeasure C n ι) (Measure.pi (fun _ : Fin n => rowMeasure M ι)) :=
  measurePreserving_pi _ _ (fun _ => coupledRowRight_measurePreserving C)

theorem row_affine_log_transport {n : ℕ} {ι : Type*} [Fintype ι]
    (C : EntryCoupling L M) (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2)
    {F : (Fin n → ι → ℂ) → ℂ} (hF : Measurable F) (hAffine : IsAffineInRows F)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖F (coupledRowsRight x)‖ - Real.log ‖F (coupledRowsLeft x)‖|)
      (coupledRowsMeasure C n ι) ∧
      (∫ x, |Real.log ‖F (coupledRowsRight x)‖ - Real.log ‖F (coupledRowsLeft x)‖|
        ∂(coupledRowsMeasure C n ι)) ≤ (n : ℝ) * C.replacementBound r₀ δ := by
  apply finite_product_coupling_transport (fun _ : Fin n => coupledRowMeasure C ι)
    (fun _ => coupledRowLeft) (fun _ => coupledRowRight)
    (fun _ => by unfold coupledRowLeft; fun_prop) (fun _ => by unfold coupledRowRight; fun_prop)
    hF.norm.log (C.replacementBound r₀ δ)
  intro i x
  obtain ⟨a, b, hb⟩ := hAffine i x
  change ∀ y, F (Function.update x i y) = a + rowLinearForm b y at hb
  have hh := coupled_affine_row_log_transport C hDL hDM hr₀ hQL hQM b a hδ hδ1
  have he : (fun y : ι → ℂ × ℂ =>
      |Real.log ‖F (Function.update x i (coupledRowRight y))‖ -
        Real.log ‖F (Function.update x i (coupledRowLeft y))‖|) =
      (fun y => |Real.log ‖coupledAffineRowLeft b a y‖ - Real.log ‖coupledAffineRowRight b a y‖|) := by
    funext y
    rw [hb, hb]
    exact abs_sub_comm _ _
  rw [he]
  exact hh

theorem row_affine_normalized_log_transport {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (C : EntryCoupling L M) (hDL : HasDiniSmallBall L.law) (hDM : HasDiniSmallBall M.law)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hQL : concentrationFunction L.law r₀ ≤ 1 / 2)
    (hQM : concentrationFunction M.law r₀ ≤ 1 / 2)
    {F : (Fin n → ι → ℂ) → ℂ} (hF : Measurable F) (hAffine : IsAffineInRows F)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun x => |Real.log ‖F (coupledRowsRight x)‖ / n - Real.log ‖F (coupledRowsLeft x)‖ / n|)
      (coupledRowsMeasure C n ι) ∧
      (∫ x, |Real.log ‖F (coupledRowsRight x)‖ / n - Real.log ‖F (coupledRowsLeft x)‖ / n|
        ∂(coupledRowsMeasure C n ι)) ≤ C.replacementBound r₀ δ := by
  have hh := row_affine_log_transport C hDL hDM hr₀ hQL hQM hF hAffine hδ hδ1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (x : Fin n → ι → ℂ × ℂ) :
      |Real.log ‖F (coupledRowsRight x)‖ / n - Real.log ‖F (coupledRowsLeft x)‖ / n| =
        |Real.log ‖F (coupledRowsRight x)‖ - Real.log ‖F (coupledRowsLeft x)‖| / n := by
    rw [← sub_div, abs_div, abs_of_pos hnR]
  simp_rw [he]
  refine ⟨hh.1.div_const _, ?_⟩
  rw [integral_div]
  apply (div_le_iff₀ hnR).mpr
  simpa only [mul_comm] using hh.2

end EllipticLaw.Section4
