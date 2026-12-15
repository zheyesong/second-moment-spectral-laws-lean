module

public import EllipticLaw.Appendix.SmallBallIndependentDifference
public import Mathlib.Probability.Independence.Basic

/-! # Conditioning on an independent summand at a fixed concentration scale -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_real_add_concentration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {s B : ℝ} (hSingle : ∀ a : ℝ, μ {ω | |X ω-a| ≤ s} ≤ ENNReal.ofReal B) (a : ℝ) :
    μ {ω | |X ω+Y ω-a| ≤ s} ≤ ENNReal.ofReal B := by
  let νX := μ.map X
  let νY := μ.map Y
  let E : Set (ℝ × ℝ) := {p | |p.2+p.1-a| ≤ s}
  have hE : MeasurableSet E := by dsimp [E]; measurability
  have hfib : ∀ y ∈ (Set.univ : Set ℝ), νX (Prod.mk y ⁻¹' E) ≤ ENNReal.ofReal B := by
    intro y _
    rw [show νX = μ.map X from rfl, Measure.map_apply hX (hE.preimage (by fun_prop))]
    have he : X ⁻¹' (Prod.mk y ⁻¹' E) = {ω | |X ω-(a-y)| ≤ s} := by
      ext ω
      simp only [E,Set.mem_preimage,Set.mem_ofPred_eq]
      have halg : X ω+y-a = X ω-(a-y) := by ring
      rw [halg]
    rw [he]
    exact hSingle (a-y)
  have hh := product_fiber_measure_bound νY νX hE MeasurableSet.univ
    (show E ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩) hfib
  simp only [measure_univ,one_mul] at hh
  have hmap : μ.map (fun ω => (Y ω,X ω)) = νY.prod νX :=
    hi.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  rw [← hmap, Measure.map_apply (hY.prodMk hX) hE] at hh
  simpa only [E,Set.preimage_ofPred_eq] using hh

theorem weighted_real_single_concentration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {C α w s : ℝ}
    (hC : 0 ≤ C) (hw : w ≠ 0) (hs : 0 < s) (hsw : s/|w| < 1)
    (hSB : ∀ a : ℂ, HasPowerSmallBall μ (fun ω => (X ω : ℂ)-a) C α) (a : ℝ) :
    μ {ω | |w*X ω-a| ≤ s} ≤ ENNReal.ofReal (C*(s/|w|)^α) := by
  have hwabs : 0 < |w| := abs_pos.mpr hw
  have hh := hSB (a/w) (s/|w|) (div_pos hs hwabs) hsw
  have he : {ω | |w*X ω-a| ≤ s} = {ω | ‖(X ω : ℂ)-(a/w : ℝ)‖ ≤ s/|w|} := by
    ext ω
    change (|w*X ω-a| ≤ s) ↔ (‖(X ω : ℂ)-(a/w : ℝ)‖ ≤ s/|w|)
    simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [le_div_iff₀ hwabs,← abs_mul]
    have halg : (X ω-a/w)*w = w*X ω-a := by rw [sub_mul,div_mul_cancel₀ _ hw,mul_comm]
    rw [halg]
  rw [he]
  simpa only [Complex.ofReal_div] using hh

end EllipticLaw
