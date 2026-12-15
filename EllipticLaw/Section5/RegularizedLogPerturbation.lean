module

public import EllipticLaw.Section5.ProfileMomentPerturbation
public import EllipticLaw.Section5.SymmetricFixedHeightLogConvergence
public import EllipticLaw.Section5.RegularizedLogUniformBounds

/-! # Symmetric profiles close in average have the same fixed-height logarithms -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000

theorem symmetric_fixedHeight_log_difference_tendsto (S T : GeneralProfileSequence)
    (hSymS : ∀ n i j, S.S n i j = S.S n j i) (hSymT : ∀ n i j, T.S n i j = T.S n j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hColsS : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M) (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hDiff : Tendsto (fun n => averageProfileDifference (S.S n) (T.S n)) atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    Tendsto (fun n => fockRegularizedLogPotential (S.S n) (a n) η z -
      fockRegularizedLogPotential (T.S n) (a n) η z) atTop (nhds 0) := by
  let XS := fun n => fockRegularizedSquaredModulus (S.S n) (a n) η z
  let XT := fun n => fockRegularizedSquaredModulus (T.S n) (a n) η z
  let τ := fun n => (fockNormalizedMatrixTrace : FockProfileMatrixAlgebra (Fin (n + 1)) →L[ℂ] ℂ)
  have hMom (k : ℕ) : Tendsto (fun n => (τ n (XS n ^ k)).re - (τ n (XT n ^ k)).re)
      atTop (nhds (0 : ℝ)) := by
    have h := regularizedSquaredModulus_moment_difference_tendsto S T hSymS hSymT hM hA
      hRowsS hRowsT hColsT a ha hDiff η z k
    simpa only [Function.comp_def, Complex.sub_re, Complex.zero_re, τ, XS, XT] using
      Complex.continuous_re.continuousAt.tendsto.comp h
  let B := (A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2
  have hsS (n : ℕ) : spectrum ℝ (XS n) ⊆ Set.Icc (η ^ 2) B :=
    fockRegularizedSquaredModulus_spectrum_interval (S.S n) (S.nonneg n)
      hM hA (hRowsS n) (hColsS n) (a n) (ha n) η z
  have hsT (n : ℕ) : spectrum ℝ (XT n) ⊆ Set.Icc (η ^ 2) B :=
    fockRegularizedSquaredModulus_spectrum_interval (T.S n) (T.nonneg n)
      hM hA (hRowsT n) (hColsT n) (a n) (ha n) η z
  have hLog : ContinuousOn Real.log (Set.Icc (η ^ 2) B) :=
    continuousOn_id.log (fun x hx => (lt_of_lt_of_le (sq_pos_of_pos hη) hx.1).ne')
  have hPoly (p : Polynomial ℝ) : Tendsto (fun n => (τ n (cfc p.eval (XS n))).re -
      (τ n (cfc p.eval (XT n))).re) atTop (nhds (0 : ℝ)) := by
    have hES (n : ℕ) := cfc_trace_polynomial_sum (τ n) (XS n)
      (fockRegularizedSquaredModulus_selfAdjoint (S.S n) (a n) η z) p
    have hET (n : ℕ) := cfc_trace_polynomial_sum (τ n) (XT n)
      (fockRegularizedSquaredModulus_selfAdjoint (T.S n) (a n) η z) p
    simp_rw [hES, hET, ← Finset.sum_sub_distrib, ← mul_sub]
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (p.natDegree + 1)) (fun k _ => (hMom k).const_mul (p.coeff k))
  have hZero : Tendsto (fun n => (τ n (cfc Real.log (XS n))).re -
      (τ n (cfc Real.log (XT n))).re) atTop (nhds (0 : ℝ)) := by
    apply tendsto_zero_of_uniform_zero_approximations
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (η ^ 2) B Real.log hLog
      (ε / 2) (by positivity)
    refine ⟨_, hPoly p, ?_⟩
    intro n
    have hBS : |(τ n (cfc Real.log (XS n))).re - (τ n (cfc p.eval (XS n))).re| ≤ ε / 2 := by
      apply fock_cfc_trace_difference_bound _ _ _ (hLog.mono (hsS n)) p.continuous.continuousOn (by positivity)
      intro x hx
      simpa only [abs_sub_comm] using (hp x (hsS n hx)).le
    have hBT : |(τ n (cfc Real.log (XT n))).re - (τ n (cfc p.eval (XT n))).re| ≤ ε / 2 := by
      apply fock_cfc_trace_difference_bound _ _ _ (hLog.mono (hsT n)) p.continuous.continuousOn (by positivity)
      intro x hx
      simpa only [abs_sub_comm] using (hp x (hsT n hx)).le
    have hRearr : (τ n (cfc Real.log (XS n))).re - (τ n (cfc Real.log (XT n))).re -
        ((τ n (cfc p.eval (XS n))).re - (τ n (cfc p.eval (XT n))).re) =
        ((τ n (cfc Real.log (XS n))).re - (τ n (cfc p.eval (XS n))).re) -
          ((τ n (cfc Real.log (XT n))).re - (τ n (cfc p.eval (XT n))).re) := by ring
    rw [hRearr]
    exact (abs_sub _ _).trans (by linarith)
  have hFinal := hZero.div_const 2
  rw [zero_div] at hFinal
  simpa only [fockRegularizedLogPotential, sub_div, XS, XT, τ] using hFinal

end EllipticLaw.Section5
