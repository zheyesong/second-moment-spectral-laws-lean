module

public import EllipticLaw.Appendix.CoordinateResampling

/-! # Fixing an initial segment of the independent coordinates -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {E : Fin N → Type*}

def fixedPrefix (k : ℕ) (x y : (i : Fin N) → E i) : (i : Fin N) → E i :=
  fun i => if i.val < k then x i else y i

theorem fixedPrefix_zero (x y : (i : Fin N) → E i) : fixedPrefix 0 x y = y := by
  funext i
  simp [fixedPrefix]

theorem fixedPrefix_all (x y : (i : Fin N) → E i) : fixedPrefix N x y = x := by
  funext i
  simp [fixedPrefix, i.isLt]

theorem fixedPrefix_measurable [∀ i, MeasurableSpace (E i)] (k : ℕ) :
    Measurable (fun p : ((i : Fin N) → E i) × ((i : Fin N) → E i) => fixedPrefix k p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i.val < k
  · simpa only [fixedPrefix, ite_eq_left hi] using! (measurable_pi_apply i).comp measurable_fst
  · simpa only [fixedPrefix, ite_eq_right hi] using! (measurable_pi_apply i).comp measurable_snd

theorem fixedPrefix_update_future (k : ℕ) (x y : (i : Fin N) → E i)
    (i : Fin N) (hi : k ≤ i.val) (z : E i) :
    fixedPrefix k x (Function.update y i z) = Function.update (fixedPrefix k x y) i z := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [fixedPrefix, show ¬i.val < k by omega]
  · simp only [fixedPrefix, Function.update_of_ne hj]

theorem fixedPrefix_update_base_future (k : ℕ) (x y : (i : Fin N) → E i)
    (i : Fin N) (hi : k ≤ i.val) (z : E i) :
    fixedPrefix k (Function.update x i z) y = fixedPrefix k x y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [fixedPrefix, show ¬i.val < k by omega]
  · simp only [fixedPrefix, Function.update_of_ne hj]

theorem fixedPrefix_succ_update (k : ℕ) (hk : k < N)
    (x y : (i : Fin N) → E i) (z : E ⟨k, hk⟩) :
    fixedPrefix (k + 1) (Function.update x ⟨k, hk⟩ z) y =
      Function.update (fixedPrefix k x y) ⟨k, hk⟩ z := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst j
    simp [fixedPrefix]
  · have hjv : j.val ≠ k := by intro h; exact hj (Fin.ext h)
    have hlt : j.val < k + 1 ↔ j.val < k := by omega
    simp only [fixedPrefix, Function.update_of_ne hj, hlt]

def futureAverage [∀ i, MeasurableSpace (E i)] (μ : (i : Fin N) → Measure (E i))
    (F : ((i : Fin N) → E i) → ℝ) (k : ℕ) (x : (i : Fin N) → E i) : ℝ :=
  ∫ y, F (fixedPrefix k x y) ∂Measure.pi μ

theorem futureAverage_measurable [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F) (k : ℕ) :
    Measurable (futureAverage μ F k) :=
  (hF.comp (fixedPrefix_measurable k)).stronglyMeasurable.integral_prod_right'.measurable

theorem futureAverage_zero [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin N) → Measure (E i)) (F : ((i : Fin N) → E i) → ℝ) (x : (i : Fin N) → E i) :
    futureAverage μ F 0 x = ∫ y, F y ∂Measure.pi μ := by simp only [futureAverage, fixedPrefix_zero]

theorem futureAverage_all [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (F : ((i : Fin N) → E i) → ℝ) (x : (i : Fin N) → E i) : futureAverage μ F N x = F x := by
  simp only [futureAverage, fixedPrefix_all, integral_const, probReal_univ, one_smul]

end EllipticLaw
