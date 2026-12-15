module

public import EllipticLaw.Section5.RegularizedModulusSpectrumBounds
public import EllipticLaw.Section5.UniformApproximationLimits
public import EllipticLaw.Section5.FockCFCTraceApproximation

/-! # Symmetric marked-tree limits determine every actual fixed-height logarithm -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem regularizedSquaredModulus_real_moments_converge (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) (η : ℝ) (z : ℂ) (k : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => (fockNormalizedMatrixTrace
      (fockRegularizedSquaredModulus (S.S n) (a n) η z ^ k)).re) atTop (nhds c) := by
  obtain ⟨c, hc⟩ := regularizedSquaredModulus_moments_converge S a hMarked hSym η z k
  exact ⟨c.re, Complex.continuous_re.continuousAt.tendsto.comp hc⟩

theorem symmetric_fixedHeight_log_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) (hCols : ∀ n j, (∑ i, S.S n i j) ≤ M)
    (ha : ∀ n i, ‖a n i‖ ≤ A) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    ∃ c : ℝ, Tendsto (fun n => fockRegularizedLogPotential (S.S n) (a n) η z)
      atTop (nhds c) := by
  have hMom := regularizedSquaredModulus_real_moments_converge S a hMarked hSym η z
  have hLog : ContinuousOn Real.log
      (Set.Icc (η ^ 2) ((A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2)) := by
    apply continuousOn_id.log
    intro x hx
    exact (lt_of_lt_of_le (sq_pos_of_pos hη) hx.1).ne'
  have hExist : ∃ c : ℝ, Tendsto (fun n => (fockNormalizedMatrixTrace
      (cfc Real.log (fockRegularizedSquaredModulus (S.S n) (a n) η z))).re) atTop (nhds c) := by
    apply converges_of_uniform_convergent_approximations
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn
      (η ^ 2) ((A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2) Real.log hLog ε hε
    refine ⟨(fun n => (fockNormalizedMatrixTrace
      (cfc p.eval (fockRegularizedSquaredModulus (S.S n) (a n) η z))).re), ?_, ?_⟩
    · classical
      choose c hc using hMom
      refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * c k, ?_⟩
      simp_rw [cfc_trace_polynomial_sum _ _
        (fockRegularizedSquaredModulus_selfAdjoint (S.S _) (a _) η z)]
      exact tendsto_finsetSum _ (fun k _ => (hc k).const_mul (p.coeff k))
    · intro n
      have hs := fockRegularizedSquaredModulus_spectrum_interval (S.S n) (S.nonneg n)
        hM hA (hRows n) (hCols n) (a n) (ha n) η z
      apply fock_cfc_trace_difference_bound _ _ _
        (hLog.mono hs) p.continuous.continuousOn hε.le
      intro x hx
      simpa only [abs_sub_comm] using (hp x (hs hx)).le
  obtain ⟨c, hc⟩ := hExist
  refine ⟨c / 2, ?_⟩
  change Tendsto (fun n => (fockNormalizedMatrixTrace
    (cfc Real.log (fockRegularizedSquaredModulus (S.S n) (a n) η z))).re / 2)
      atTop (nhds (c / 2))
  exact hc.div_const 2

end EllipticLaw.Section5
