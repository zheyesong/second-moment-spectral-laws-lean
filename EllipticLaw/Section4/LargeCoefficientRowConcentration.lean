module

public import EllipticLaw.Section4.IndependentComplexConcentration
public import EllipticLaw.Section4.SmallCoefficientRowConcentration

/-! # A large coefficient reduces concentration to the entry law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem complex_weighted_disk_preimage {b a : ℂ} (hb : b ≠ 0) (r : ℝ) :
    {z : ℂ | ‖b * z - a‖ ≤ r} = {z : ℂ | ‖z - a / b‖ ≤ r / ‖b‖} := by
  ext z
  change (‖b * z - a‖ ≤ r) ↔ (‖z - a / b‖ ≤ r / ‖b‖)
  rw [le_div_iff₀ (norm_pos_iff.mpr hb), ← norm_mul]
  have he : (z - a / b) * b = b * z - a := by
    rw [sub_mul, div_mul_cancel₀ _ hb, mul_comm z b]
  rw [he]

theorem largeCoefficient_row_concentration {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (b : ι → ℂ) {r : ℝ} (hr : 0 < r)
    (i : ι) (hi : Real.sqrt r ≤ ‖b i‖) (w : ℂ) :
    (rowMeasure L ι).real {x | ‖rowLinearForm b x - w‖ ≤ r} ≤ concentrationFunction L.law (Real.sqrt r) := by
  classical
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hbi : b i ≠ 0 := norm_pos_iff.mp (hsr.trans_le hi)
  have hquot : r / ‖b i‖ ≤ Real.sqrt r := by
    apply (div_le_iff₀ (hsr.trans_le hi)).mpr
    have hh := mul_le_mul_of_nonneg_left hi hsr.le
    nlinarith [Real.sq_sqrt hr.le]
  have hSingle (a : ℂ) :
      (rowMeasure L ι) {x | ‖b i * x i - a‖ ≤ r} ≤ ENNReal.ofReal (concentrationFunction L.law (Real.sqrt r)) := by
    have he : {x : ι → ℂ | ‖b i * x i - a‖ ≤ r} =
        (fun x : ι → ℂ => x i) ⁻¹' {z : ℂ | ‖z - a / b i‖ ≤ r / ‖b i‖} := by
      have hh := congrArg (fun s : Set ℂ => (fun x : ι → ℂ => x i) ⁻¹' s)
        (complex_weighted_disk_preimage (a := a) hbi r)
      exact hh
    rw [he, ← Measure.map_apply (measurable_pi_apply i) (by measurability)]
    change (Measure.map (fun x : ι → ℂ => x i) (Measure.pi (fun _ : ι => L.law))) _ ≤ _
    rw [(measurePreserving_eval (fun _ : ι => L.law) i).map_eq]
    exact (measure_le_ofReal_concentration L.law _ _).trans
      (ENNReal.ofReal_le_ofReal (concentrationFunction_monotone L.law hquot))
  have hInd : iIndepFun (fun j (x : ι → ℂ) => b j * x j) (rowMeasure L ι) :=
    iIndepFun_pi (μ := fun _ => L.law) (fun j => (by fun_prop : Measurable (fun z : ℂ => b j * z)).aemeasurable)
  let Y : (ι → ℂ) → ℂ := fun x => ∑ j ∈ Finset.univ.erase i, b j * x j
  have hY : Measurable Y := by unfold Y; fun_prop
  have hind : IndepFun (fun x : ι → ℂ => b i * x i) Y (rowMeasure L ι) := by
    have hh := (hInd.indepFun_finsetSum_of_notMem (fun j => by fun_prop)
      (by simp : i ∉ Finset.univ.erase i)).symm
    have he : (∑ j ∈ Finset.univ.erase i, fun x : ι → ℂ => b j * x j) = Y := by
      funext x
      simp only [Finset.sum_apply, Y]
    rw [he] at hh
    exact hh
  have hh := independent_complex_add_concentration (rowMeasure L ι) (by fun_prop) hY hind hSingle w
  have he (x : ι → ℂ) : b i * x i + Y x = rowLinearForm b x := by
    unfold Y rowLinearForm
    rw [add_comm]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  simp_rw [he] at hh
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa only [← Measure.real_def, ENNReal.toReal_ofReal (concentrationFunction_nonneg L.law _)] using ht

end EllipticLaw.Section4
