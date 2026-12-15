module

public import EllipticLaw.Appendix.CoordinateDerivatives
public import EllipticLaw.Appendix.RadiusCubeMeasure

/-! # Appendix A.5: the uniform finite-dimensional cube logarithmic Sobolev inequality -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem radiusCube_logSobolev (R : ℝ) [Fact (0 < R)] (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (g : Fin n → (Fin n → ℝ) → ℝ) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hD : HasCoordinateDerivatives f g) :
    functionalEntropy (radiusCubeProbability R n) (fun x => f (radiusCubeReal x) ^ 2) ≤
      (16 * R ^ 2) * ∫ x, coordinateDerivativeEnergy g (radiusCubeReal x) ∂radiusCubeProbability R n := by
  induction n with
  | zero =>
    have he : (fun x : RadiusCubeSample R 0 => f (radiusCubeReal x) ^ 2) = (fun _ => f 0 ^ 2) := by
      funext x
      congr 2
      ext i
      exact Fin.elim0 i
    rw [he]
    simp [functionalEntropy, coordinateDerivativeEnergy]
  | succ n ih =>
    let μ := radiusIntervalProbability R
    let ν := radiusCubeProbability R n
    let V : RadiusIntervalCoordinate R × RadiusCubeSample R n → (Fin (n + 1) → ℝ) :=
      fun p => Fin.cons (p.1 : ℝ) (radiusCubeReal p.2)
    let F : RadiusIntervalCoordinate R × RadiusCubeSample R n → ℝ := fun p => f (V p)
    let H : RadiusIntervalCoordinate R × RadiusCubeSample R n → ℝ := fun p => g 0 (V p) ^ 2
    let T : RadiusIntervalCoordinate R × RadiusCubeSample R n → ℝ := fun p => ∑ i : Fin n, g i.succ (V p) ^ 2
    have hV : Continuous V := (finCons_continuous n).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ((radiusCubeReal_continuous R n).comp continuous_snd))
    have hF : Continuous F := hf.comp hV
    have hH : Continuous H := ((hg 0).comp hV).pow 2
    have hT : Continuous T := by
      unfold T
      fun_prop
    have hHi : Integrable H (μ.prod ν) := continuous_compact_real_integrable _ hH
    have hTi : Integrable T (μ.prod ν) := continuous_compact_real_integrable _ hT
    obtain ⟨B, hB, hb⟩ := continuous_compact_real_bound hF
    have hG : Measurable (fun p => F p ^ 2) := (hF.pow 2).measurable
    have hGn : ∀ p, 0 ≤ F p ^ 2 := fun _ => sq_nonneg _
    have hGb : ∀ p, F p ^ 2 ≤ B ^ 2 := fun p => by nlinarith [hb p, sq_abs (F p), abs_nonneg (F p)]
    have htensor := entropy_tensorization_two_nonnegative μ ν hG (sq_nonneg B) hGn hGb
    have hcond1 := conditionalEntropy_integrable μ ν hG (sq_nonneg B) hGn hGb
    have hcond2 := conditionalEntropy_integrable ν μ (hG.comp measurable_swap) (sq_nonneg B)
      (fun p => hGn p.swap) (fun p => hGb p.swap)
    have htail : ∀ a : RadiusIntervalCoordinate R,
        functionalEntropy ν (fun x => F (a, x) ^ 2) ≤ (16 * R ^ 2) * ∫ x, T (a, x) ∂ν := by
      intro a
      have hc : Continuous (fun x : Fin n → ℝ => (Fin.cons (a : ℝ) x : Fin (n + 1) → ℝ)) := by
        simpa only [Function.comp_def, id_eq] using!
        (finCons_continuous n).comp (continuous_const.prodMk continuous_id)
      exact ih (fun x => f (Fin.cons (a : ℝ) x)) (fun i x => g i.succ (Fin.cons (a : ℝ) x))
        (hf.comp hc) (fun i => (hg i.succ).comp hc) (hD.tail (a : ℝ))
    have hhead : ∀ x : RadiusCubeSample R n,
        functionalEntropy μ (fun a => F (a, x) ^ 2) ≤ (16 * R ^ 2) * ∫ a, H (a, x) ∂μ := by
      intro x
      have hc : Continuous (fun t : ℝ => (Fin.cons t (radiusCubeReal x) : Fin (n + 1) → ℝ)) := by
        simpa only [Function.comp_def, id_eq] using!
        (finCons_continuous n).comp (continuous_id.prodMk continuous_const)
      exact radiusInterval_logSobolev R ((hg 0).comp hc) (hD.head (radiusCubeReal x))
    have htailInt : Integrable (fun a => (16 * R ^ 2) * ∫ x, T (a, x) ∂ν) μ := hTi.integral_prod_left.const_mul (16 * R ^ 2)
    have hheadInt : Integrable (fun x => (16 * R ^ 2) * ∫ a, H (a, x) ∂μ) ν := hHi.integral_prod_right.const_mul (16 * R ^ 2)
    have htailBound := integral_mono hcond1 htailInt htail
    have hheadBound := integral_mono hcond2 hheadInt hhead
    rw [integral_const_mul, ← integral_prod T hTi] at htailBound
    rw [integral_const_mul, ← integral_prod_symm H hHi] at hheadBound
    have hproduct : functionalEntropy (μ.prod ν) (fun p => F p ^ 2) ≤
        (16 * R ^ 2) * (∫ p, T p ∂μ.prod ν) + (16 * R ^ 2) * ∫ p, H p ∂μ.prod ν :=
      htensor.trans (add_le_add htailBound hheadBound)
    let e := radiusCubeSplit R n
    have heMP := MeasurePreserving.symm e (radiusCubeSplit_measurePreserving R n)
    have heval : ∀ p, radiusCubeReal (e.symm p) = V p := by
      intro p
      rw [radiusCubeSplit_symm, radiusCubeReal_cons]
    have hEntropy : functionalEntropy (radiusCubeProbability R (n + 1)) (fun x => f (radiusCubeReal x) ^ 2) =
        functionalEntropy (μ.prod ν) (fun p => F p ^ 2) := by
      have hh := functionalEntropy_comp_measurePreserving heMP
        (((hf.comp (radiusCubeReal_continuous R (n + 1))).pow 2).measurable)
      have hfun : (fun p => f (radiusCubeReal (e.symm p)) ^ 2) = (fun p => F p ^ 2) := by
        funext p
        rw [heval]
      simp only [Pi.pow_apply, Function.comp_def] at hh
      rw [hfun] at hh
      exact hh.symm
    have hEnergy : (∫ p, T p + H p ∂μ.prod ν) =
        ∫ x, coordinateDerivativeEnergy g (radiusCubeReal x) ∂radiusCubeProbability R (n + 1) := by
      have hh := integral_comp_measurePreserving heMP
        ((coordinateDerivativeEnergy_continuous hg).comp (radiusCubeReal_continuous R (n + 1))).measurable.aestronglyMeasurable
      have hfun : (fun p => coordinateDerivativeEnergy g (radiusCubeReal (e.symm p))) =
          (fun p => T p + H p) := by
        funext p
        rw [heval, coordinateDerivativeEnergy_cons]
        dsimp only [T, H, V, coordinateDerivativeEnergy]
        ring
      simp only [Function.comp_def] at hh
      rw [hfun] at hh
      exact hh
    rw [hEntropy]
    calc
      _ ≤ (16 * R ^ 2) * (∫ p, T p ∂μ.prod ν) + (16 * R ^ 2) * ∫ p, H p ∂μ.prod ν := hproduct
      _ = (16 * R ^ 2) * ∫ p, T p + H p ∂μ.prod ν := by rw [integral_add hTi hHi]; ring
      _ = _ := by rw [hEnergy]

end EllipticLaw
