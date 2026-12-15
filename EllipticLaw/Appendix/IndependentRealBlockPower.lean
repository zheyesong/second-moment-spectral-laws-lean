module

public import EllipticLaw.Appendix.WeightedPowerMomentSmallBall
public import EllipticLaw.Appendix.RealProjectionNormalization

/-! # Real linear forms over arbitrarily many independent coordinate blocks -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_real_block_powerSmallBall_general {C M α : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
      (X : (i : ι) → Ω → Coordinates (d i)),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, Integrable (fun ω => ‖X i ω‖^2) μ) →
      (∀ i, (∫ ω, ‖X i ω‖^2 ∂μ) ≤ M) →
      (∀ i (l : Fin (d i) → ℝ), realRowEnergy l = 1 → ∀ a : ℂ,
        HasPowerSmallBall μ (fun ω => (realCoordinateProjection l (X i ω) : ℂ)-a) C α) →
      ∀ (a : (i : ι) → Fin (d i) → ℝ), (∑ i, realRowEnergy (a i)) = 1 → ∀ z : ℂ,
        HasPowerSmallBall μ
          (fun ω => ((∑ i, realCoordinateProjection (a i) (X i ω) : ℝ) : ℂ)-z) A (α/(1+α)) := by
  classical
  obtain ⟨A,hA,hweighted⟩ := weighted_powerSmallBall_of_block_bounds hC hM hα
  refine ⟨A,hA,?_⟩
  intro ι Ω _ _ μ _ d hd X hX hi hXi hXm hProj a ha z
  choose r l hr hrsq hl heval using (fun i => real_row_unit_decomposition (hd i) (a i))
  let Y : ι → Ω → ℝ := fun i ω => realCoordinateProjection (l i) (X i ω)
  have hPr : ∀ i, Measurable (fun x : Coordinates (d i) => realCoordinateProjection (l i) x) := by
    intro i
    unfold realCoordinateProjection
    fun_prop
  have hY : ∀ i, Measurable (Y i) := fun i => (hPr i).comp (hX i)
  have hiY : iIndepFun Y μ := hi.comp
    (fun i x => realCoordinateProjection (l i) x) hPr
  have hbound : ∀ i ω, Y i ω^2 ≤ ‖X i ω‖^2 := by
    intro i ω
    have hh := realCoordinateProjection_square_bound (l i) (X i ω)
    rw [hl i,one_mul] at hh
    exact hh
  have hYi : ∀ i, Integrable (fun ω => Y i ω^2) μ := by
    intro i
    apply (hXi i).mono' (hY i |>.pow_const 2 |>.aestronglyMeasurable)
    filter_upwards [] with ω
    change ‖Y i ω^2‖ ≤ ‖X i ω‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound i ω
  have hYm : ∀ i, (∫ ω, Y i ω^2 ∂μ) ≤ M := fun i =>
    (integral_mono (hYi i) (hXi i) (hbound i)).trans (hXm i)
  have hSB : ∀ i z, HasPowerSmallBall μ (fun ω => (Y i ω : ℂ)-z) C α :=
    fun i z => hProj i (l i) (hl i) z
  have hw : ∑ i, r i^2 = 1 := by simp_rw [hrsq]; exact ha
  have hh := hweighted μ Y hY hiY hYi hYm hSB r hw z
  have he : ∀ ω, (∑ i, r i*Y i ω) = ∑ i, realCoordinateProjection (a i) (X i ω) := by
    intro ω
    apply Finset.sum_congr rfl
    intro i _
    exact (heval i (X i ω)).symm
  simpa only [he] using hh

end EllipticLaw
