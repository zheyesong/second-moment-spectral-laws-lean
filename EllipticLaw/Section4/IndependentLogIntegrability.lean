module

public import EllipticLaw.Section4.RowReplacementTheorem
public import EllipticLaw.Section4.DiniNonconcentration

/-! # Logarithmic integrability from independent-copy differences

Uniform row replacement first bounds the difference of two independent full
samples. Fubini then chooses one integrable section, so individual logarithms
are integrable without an induction on their coefficient polynomials.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem integrable_of_independent_difference {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Ω → ℝ} (hH : Measurable H)
    (hI : Integrable (fun p : Ω × Ω => |H p.1 - H p.2|) (μ.prod μ)) : Integrable H μ := by
  obtain ⟨x, hx⟩ := hI.prod_right_ae.exists
  have hi : Integrable (fun y => H y - H x) μ := by
    apply hx.mono' (hH.sub_const (H x)).aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_sub_comm]
  apply (hi.add (integrable_const (H x))).congr
  filter_upwards [] with y
  change H y - H x + H x = H y
  ring

def independentEntryCoupling (L : CenteredUnitLaw) : EntryCoupling L L where
  law := L.law.prod L.law
  probability := inferInstance
  fst_law := measurePreserving_fst.map_eq
  snd_law := measurePreserving_snd.map_eq

theorem independentCoupledRowPair_measurePreserving (L : CenteredUnitLaw) (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun x : ι → ℂ × ℂ => (coupledRowLeft x, coupledRowRight x))
      (coupledRowMeasure (independentEntryCoupling L) ι) ((rowMeasure L ι).prod (rowMeasure L ι)) :=
  measurePreserving_arrowProdEquivProdArrow ℂ ℂ ι (fun _ => L.law) (fun _ => L.law)

theorem independentCoupledRowsPair_measurePreserving (L : CenteredUnitLaw) (n : ℕ) (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun x : Fin n → ι → ℂ × ℂ => (coupledRowsLeft x, coupledRowsRight x))
      (coupledRowsMeasure (independentEntryCoupling L) n ι)
      ((Measure.pi (fun _ : Fin n => rowMeasure L ι)).prod (Measure.pi (fun _ : Fin n => rowMeasure L ι))) := by
  have hP := measurePreserving_pi (fun _ : Fin n => coupledRowMeasure (independentEntryCoupling L) ι)
    (fun _ : Fin n => (rowMeasure L ι).prod (rowMeasure L ι))
    (fun _ => independentCoupledRowPair_measurePreserving L ι)
  have hS := measurePreserving_arrowProdEquivProdArrow (ι → ℂ) (ι → ℂ) (Fin n)
    (fun _ => rowMeasure L ι) (fun _ => rowMeasure L ι)
  exact hS.comp hP

theorem row_affine_log_integrable (L : EntryLaw) {n : ℕ} {ι : Type*} [Fintype ι]
    {F : (Fin n → ι → ℂ) → ℂ} (hF : Measurable F) (hAffine : IsAffineInRows F) :
    Integrable (fun x => Real.log ‖F x‖) (Measure.pi (fun _ : Fin n => rowMeasure L.toCenteredUnitLaw ι)) := by
  obtain ⟨r₀, hr₀, _, hQ⟩ := exists_dini_nonconcentration_scale L.law L.dini
  have hh := row_affine_log_transport (independentEntryCoupling L.toCenteredUnitLaw) L.dini L.dini
    hr₀ hQ hQ hF hAffine (δ := 1) zero_lt_one le_rfl
  let μ := Measure.pi (fun _ : Fin n => rowMeasure L.toCenteredUnitLaw ι)
  let H : (Fin n → ι → ℂ) → ℝ := fun x => Real.log ‖F x‖
  have hH : Measurable H := hF.norm.log
  have htest : Measurable (fun p : (Fin n → ι → ℂ) × (Fin n → ι → ℂ) => |H p.1 - H p.2|) :=
    ((hH.comp measurable_fst).sub (hH.comp measurable_snd)).abs
  have hcoupled : Integrable (fun x => |H (coupledRowsLeft x) - H (coupledRowsRight x)|)
      (coupledRowsMeasure (independentEntryCoupling L.toCenteredUnitLaw) n ι) := by
    apply hh.1.congr
    filter_upwards [] with x
    exact abs_sub_comm _ _
  have hi : Integrable (fun p : (Fin n → ι → ℂ) × (Fin n → ι → ℂ) => |H p.1 - H p.2|) (μ.prod μ) :=
    ((independentCoupledRowsPair_measurePreserving L.toCenteredUnitLaw n ι).integrable_comp htest.aestronglyMeasurable).mp hcoupled
  exact integrable_of_independent_difference μ hH hi

end EllipticLaw.Section4
