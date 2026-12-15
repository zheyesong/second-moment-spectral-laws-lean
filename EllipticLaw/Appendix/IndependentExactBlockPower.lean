module

public import EllipticLaw.Appendix.WeightedExactPowerConcentration
public import EllipticLaw.Appendix.RealProjectionNormalization

/-! # Exact two-fifths concentration for independent real coordinate block forms -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_exact_powerSmallBall {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i a, HasPowerSmallBall μ (fun ω => (X i ω : ℂ) - a) C (2 / 5)) →
      (∀ i (q : ℝ), 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (X i)) t‖ ^ q) ∧
        (∫ t, ‖charFun (μ.map (X i)) t‖ ^ q) ≤ K / Real.sqrt q) →
      ∀ w : ι → ℝ, (∑ i, (w i) ^ 2 = 1) → ∀ a : ℂ,
        HasPowerSmallBall μ (fun ω => ((∑ i, w i * X i ω : ℝ) : ℂ) - a) A (2 / 5) := by
  obtain ⟨A, hA, hbound⟩ := weighted_exact_concentration_from_fourier_powers hC hK
  refine ⟨A, hA, ?_⟩
  intro ι Ω _ _ μ _ X hX hi hSB hgap w hw a s hs hs1
  have hh := hbound μ X hX hi w hw hSB hgap a.re s hs hs1
  have hsub : {ω | ‖((∑ i, w i * X i ω : ℝ) : ℂ) - a‖ ≤ s} ⊆
      {ω | |(∑ i, w i * X i ω) - a.re| ≤ s} := by
    intro ω hω
    have hp := Complex.abs_re_le_norm (((∑ i, w i * X i ω : ℝ) : ℂ) - a)
    simp only [Complex.sub_re, Complex.ofReal_re] at hp
    exact hp.trans hω
  rw [← ofReal_measureReal (μ := μ) (s := {ω | ‖((∑ i, w i * X i ω : ℝ) : ℂ) - a‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hh)

theorem independent_real_block_exactPowerSmallBall {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
      (X : (i : ι) → Ω → Coordinates (d i)),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ a : ℂ,
        HasPowerSmallBall μ (fun ω => (realCoordinateProjection l (X i ω) : ℂ) - a) C (2 / 5)) →
      (∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ q : ℝ, 4 ≤ q →
        Integrable (fun t => ‖charFun (μ.map (fun ω => realCoordinateProjection l (X i ω))) t‖ ^ q) ∧
          (∫ t, ‖charFun (μ.map (fun ω => realCoordinateProjection l (X i ω))) t‖ ^ q) ≤ K / Real.sqrt q) →
      ∀ (a : (i : ι) → Fin (d i) → ℝ), (∑ i, realRowEnergy (a i)) = 1 → ∀ z : ℂ,
        HasPowerSmallBall μ
          (fun ω => ((∑ i, realCoordinateProjection (a i) (X i ω) : ℝ) : ℂ) - z) A (2 / 5) := by
  classical
  obtain ⟨A, hA, hweighted⟩ := weighted_exact_powerSmallBall hC hK
  refine ⟨A, hA, ?_⟩
  intro ι Ω _ _ μ _ d hd X hX hi hProj hGlobal a ha z
  choose r l hr hrsq hl heval using (fun i => real_row_unit_decomposition (hd i) (a i))
  let Y : ι → Ω → ℝ := fun i ω => realCoordinateProjection (l i) (X i ω)
  have hPr : ∀ i, Measurable (fun x : Coordinates (d i) => realCoordinateProjection (l i) x) := by
    intro i
    unfold realCoordinateProjection
    fun_prop
  have hY : ∀ i, Measurable (Y i) := fun i => (hPr i).comp (hX i)
  have hiY : iIndepFun Y μ := hi.comp (fun i x => realCoordinateProjection (l i) x) hPr
  have hSB : ∀ i b, HasPowerSmallBall μ (fun ω => (Y i ω : ℂ) - b) C (2 / 5) :=
    fun i b => hProj i (l i) (hl i) b
  have hgap : ∀ i (q : ℝ), 4 ≤ q → Integrable (fun t => ‖charFun (μ.map (Y i)) t‖ ^ q) ∧
      (∫ t, ‖charFun (μ.map (Y i)) t‖ ^ q) ≤ K / Real.sqrt q :=
    fun i q hq => hGlobal i (l i) (hl i) q hq
  have hw : ∑ i, r i ^ 2 = 1 := by simp_rw [hrsq]; exact ha
  have hh := hweighted μ Y hY hiY hSB hgap r hw z
  have he : ∀ ω, (∑ i, r i * Y i ω) = ∑ i, realCoordinateProjection (a i) (X i ω) := by
    intro ω
    apply Finset.sum_congr rfl
    intro i _
    exact (heval i (X i ω)).symm
  simpa only [he] using hh

end EllipticLaw
