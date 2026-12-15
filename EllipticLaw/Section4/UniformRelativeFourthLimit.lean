module

public import EllipticLaw.Section4.IntegratedRelativeFourth
public import EllipticLaw.Section4.UniformFixedMomentLimit
public import EllipticLaw.Section4.BoundedDiffuseEnvelope

/-! # The uniform integrated relative fourth-moment limit (4.7)

The bound holds uniformly over the diagonal centers and permutation phases.
The profile may be made diffuse by bounded-cost row and column rescaling.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def localRelativeFourthIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : CenteredUnitLaw) (w : PermutationPhases ι) (S : Profile ι) (a : ι → ℂ) (E : Set ℂ) : ℝ :=
  ∫ z in E, phaseRelativeFourthMoment L w S a z

theorem uniform_integrated_relative_fourth_small (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ u ∂L.law, ‖u‖ ≤ R)
    (hThird : ∀ a d : ℕ, a + d = 3 → (∫ u : ℂ, u ^ a * conj u ^ d ∂L.law) = 0)
    (S : GeneralProfileSequence) (r c : (n : ℕ) → Fin (n + 1) → ℝ)
    (hr : ∀ n i, 0 ≤ r n i) (hc : ∀ n i, 0 ≤ c n i)
    {M : ℝ} (hM : 0 < M)
    (hrow : ∀ n i, ∑ j, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hcol : ∀ n j, ∑ i, rescaleProfile (S.S n) (r n) (c n) i j ≤ M)
    (hDiff : VanishingMaxEntry (S.rescale r c))
    (hCost : BddAbove (Set.range (fun n => rescalingCost (r n) (c n))))
    (E : Set ℂ) [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ (w : PermutationPhases (Fin (n + 1))) (a : Fin (n + 1) → ℂ),
      IntegrableOn (phaseRelativeFourthMoment L w (S.S n) a) E ∧
      0 ≤ localRelativeFourthIntegral L w (S.S n) a E ∧ localRelativeFourthIntegral L w (S.S n) a E < η := by
  obtain ⟨ε, hεunit, hEntry, hεlim⟩ := bounded_diffuse_profile_envelope (S.rescale r c) hDiff hM hrow
  obtain ⟨B, hB⟩ := hCost
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCostC (n : ℕ) : rescalingCost (r n) (c n) ≤ C :=
    (hB (Set.mem_range_self n)).trans (le_max_left _ _)
  let ν := (volume : Measure ℂ).restrict E
  let A := ν.real Set.univ * Real.log 3 + 2 * (ν.real Set.univ * (C + Real.log (1 + M)) + Real.pi)
  have hMass : 0 ≤ ν.real Set.univ := measureReal_nonneg
  have hLog : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let D := fun m => ν.real Set.univ * fourthCycleCoefficient (∫ u, ‖u‖ ^ 4 ∂L.law) m m
  let F := fun n (θ : PermutationPhases (Fin (n + 1)) × (Fin (n + 1) → ℂ)) =>
    localRelativeFourthIntegral L θ.1 (S.S n) θ.2 E
  have hInt (n : ℕ) (w : PermutationPhases (Fin (n + 1))) (a : Fin (n + 1) → ℂ) (m : ℕ) (hm : 0 < m) :=
    integrated_relative_fourth_bound L hR hThird w (S.S n) a (S.nonneg n) (r n) (c n) (hr n) (hc n)
      hM (hrow n) (hcol n) (hεunit n).1 (hεunit n).2 (hEntry n) hm hm E
  have hBound : ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, ∀ θ, 0 ≤ F n θ ∧ F n θ ≤ A / m + D m * ε n := by
    intro m hm
    exact Filter.Eventually.of_forall (fun n θ => by
      have hh := hInt n θ.1 θ.2 m hm
      refine ⟨integral_nonneg_of_ae hh.2.1, hh.2.2.trans ?_⟩
      have hp := mul_le_mul_of_nonneg_left (hCostC n) hMass
      have hp' := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hp (le_refl (ν.real Set.univ * Real.log (1 + M) + Real.pi)))
          (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have he : 2 * (ν.real Set.univ * (rescalingCost (r n) (c n) + Real.log (1 + M)) + Real.pi) / (m : ℝ) ≤
          2 * (ν.real Set.univ * (C + Real.log (1 + M)) + Real.pi) / m := by
        convert hp' using 1 <;> ring
      calc
        _ ≤ ν.real Set.univ * Real.log 3 / (m : ℝ) +
            2 * (ν.real Set.univ * (C + Real.log (1 + M)) + Real.pi) / m + D m * ε n :=
          add_le_add (add_le_add (le_refl _) he) (le_refl _)
        _ = A / (m : ℝ) + D m * ε n := by dsimp [A]; ring)
  intro η hη
  filter_upwards [uniform_small_of_fixed_moment_bounds F hεlim hA D hBound η hη] with n hn
  intro w a
  exact ⟨(hInt n w a 1 (by decide)).1, (hn (w, a)).1, (hn (w, a)).2⟩

end EllipticLaw.Section4
