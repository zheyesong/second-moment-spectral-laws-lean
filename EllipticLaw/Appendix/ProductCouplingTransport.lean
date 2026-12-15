module

public import EllipticLaw.Appendix.UniformFiberIntegral
public import EllipticLaw.Appendix.FutureAveragingGeometry

/-! # Finite-product transport by replacing one coupled coordinate at a time -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {E X : Fin N → Type*}

def coupledPrefix (L R : (i : Fin N) → E i → X i) (k : ℕ) (x : (i : Fin N) → E i) :
    (i : Fin N) → X i := fun i => if i.val < k then R i (x i) else L i (x i)

theorem coupledPrefix_zero (L R : (i : Fin N) → E i → X i) (x : (i : Fin N) → E i) :
    coupledPrefix L R 0 x = fun i => L i (x i) := by funext i; simp [coupledPrefix]

theorem coupledPrefix_all (L R : (i : Fin N) → E i → X i) (x : (i : Fin N) → E i) :
    coupledPrefix L R N x = fun i => R i (x i) := by funext i; simp [coupledPrefix, i.isLt]

theorem coupledPrefix_measurable [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (X i)]
    (L R : (i : Fin N) → E i → X i) (hL : ∀ i, Measurable (L i))
    (hR : ∀ i, Measurable (R i)) (k : ℕ) : Measurable (coupledPrefix L R k) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i.val < k
  · simpa only [coupledPrefix, ite_eq_left hi] using! (hR i).comp (measurable_pi_apply i)
  · simpa only [coupledPrefix, ite_eq_right hi] using! (hL i).comp (measurable_pi_apply i)

theorem coupledPrefix_update_step (L R : (i : Fin N) → E i → X i)
    (x : (i : Fin N) → E i) (i : Fin N) (y : E i) :
    coupledPrefix L R i.val (Function.update x i y) =
      Function.update (coupledPrefix L R i.val x) i (L i y) ∧
    coupledPrefix L R (i.val + 1) (Function.update x i y) =
      Function.update (coupledPrefix L R i.val x) i (R i y) := by
  constructor <;> funext j
  · by_cases hj : j = i
    · subst j; simp [coupledPrefix]
    · simp only [coupledPrefix, Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst j; simp [coupledPrefix]
    · have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp only [coupledPrefix, Function.update_of_ne hj, he]

theorem finite_product_coupling_transport [∀ i, MeasurableSpace (E i)]
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin N) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (L R : (i : Fin N) → E i → X i) (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    {F : ((i : Fin N) → X i) → ℝ} (hF : Measurable F) (B : ℝ)
    (hstep : ∀ (i : Fin N) (x : (j : Fin N) → X j),
      Integrable (fun y => |F (Function.update x i (R i y)) - F (Function.update x i (L i y))|) (μ i) ∧
      (∫ y, |F (Function.update x i (R i y)) - F (Function.update x i (L i y))| ∂μ i) ≤ B) :
    Integrable (fun x => |F (fun i => R i (x i)) - F (fun i => L i (x i))|) (Measure.pi μ) ∧
      (∫ x, |F (fun i => R i (x i)) - F (fun i => L i (x i))| ∂Measure.pi μ) ≤ (N : ℝ) * B := by
  let H : ℕ → ((i : Fin N) → E i) → ℝ := fun k x => F (coupledPrefix L R k x)
  have hm (k : ℕ) : Measurable (H k) := hF.comp (coupledPrefix_measurable L R hL hR k)
  let Δ : ℕ → ((i : Fin N) → E i) → ℝ := fun k x => |H (k + 1) x - H k x|
  have hΔm (k : ℕ) : Measurable (Δ k) := ((hm (k + 1)).sub (hm k)).abs
  have hΔ (i : Fin N) : Integrable (Δ i.val) (Measure.pi μ) ∧
      (∫ x, Δ i.val x ∂Measure.pi μ) ≤ B := by
    have hMP := coordinateResampling_measurePreserving μ i
    have heq (x : (j : Fin N) → E j) (y : E i) :
        Δ i.val (Function.update x i y) =
          |F (Function.update (coupledPrefix L R i.val x) i (R i y)) -
            F (Function.update (coupledPrefix L R i.val x) i (L i y))| := by
      simp only [Δ, H, (coupledPrefix_update_step L R x i y).1,
        (coupledPrefix_update_step L R x i y).2]
    have hj := integrable_of_uniform_nonnegative_fibers (Measure.pi μ) (μ i)
      ((hΔm i.val).comp hMP.measurable) (fun p => abs_nonneg _) B (fun x => by
        simpa only [Function.comp_def, heq] using! hstep i (coupledPrefix L R i.val x))
    have hi := (hMP.integrable_comp (hΔm i.val).aestronglyMeasurable).mp hj.1
    refine ⟨hi, ?_⟩
    have hjb := hj.2
    dsimp only [Function.comp_def] at hjb
    rw [integral_comp_measurePreserving hMP (hΔm i.val).aestronglyMeasurable] at hjb
    exact hjb
  have hs : Integrable (fun x => ∑ k ∈ Finset.range N, Δ k x) (Measure.pi μ) := by
    exact integrable_finsetSum _ (fun k hk => (hΔ ⟨k, Finset.mem_range.mp hk⟩).1)
  have hp (x : (i : Fin N) → E i) :
      |F (fun i => R i (x i)) - F (fun i => L i (x i))| ≤ ∑ k ∈ Finset.range N, Δ k x := by
    have hh := dist_le_range_sum_dist (fun k => H k x) N
    simpa only [Real.dist_eq, H, coupledPrefix_zero, coupledPrefix_all, Δ, abs_sub_comm] using! hh
  have ht : Measurable (fun x : (i : Fin N) → E i =>
      |F (fun i => R i (x i)) - F (fun i => L i (x i))|) := by
    have hleft := hm 0
    have hright := hm N
    simpa only [H, coupledPrefix_zero, coupledPrefix_all] using! (hright.sub hleft).abs
  have hi := hs.mono_nonneg ht.aestronglyMeasurable
    (ae_of_all _ (fun x => abs_nonneg _)) (ae_of_all _ hp)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, ∑ k ∈ Finset.range N, Δ k x ∂Measure.pi μ :=
      integral_mono_ae hi hs (ae_of_all _ hp)
    _ = ∑ k ∈ Finset.range N, ∫ x, Δ k x ∂Measure.pi μ :=
      integral_finsetSum _ (fun k hk => (hΔ ⟨k, Finset.mem_range.mp hk⟩).1)
    _ ≤ ∑ _k ∈ Finset.range N, B :=
      Finset.sum_le_sum (fun k hk => (hΔ ⟨k, Finset.mem_range.mp hk⟩).2)
    _ = _ := by simp

end EllipticLaw
