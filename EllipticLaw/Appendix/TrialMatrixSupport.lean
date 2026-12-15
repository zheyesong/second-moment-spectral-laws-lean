module

public import EllipticLaw.Appendix.TrialDiagonalMass
public import EllipticLaw.Appendix.DiagonalExpansion

/-! # Appendix A.2: the trial matrix is supported by the repaired profile -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem trial_matrix_supported_by_repair (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (good : Finset ι) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ i j, addDiagonal S (fun _ => ε) i j = 0 →
      diagonalCompletion (trialOffDiagonal S good c) i j = 0 := by
  apply diagonalCompletion_supported
  · intro i
    have h : 0 < addDiagonal S (fun _ => ε) i i := by
      simpa [addDiagonal] using add_pos_of_nonneg_of_pos (hS i i) hε
    exact h.ne'
  · intro i j hij
    by_cases he : i = j
    · subst j
      exact trialOffDiagonal_diag S good c i
    · have hs : S i j = 0 := by simpa [addDiagonal, he] using hij
      simp [trialOffDiagonal, hs]

theorem supported_trial_properties (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hcol : ∀ j, ∑ i, S i j ≤ 1)
    (good : Finset ι) (t δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hc : 0 < t + δ + ε)
    (hrowLower : ∀ i ∈ good, t - δ ≤ ∑ j, S i j)
    (hrowUpper : ∀ i ∈ good, ∑ j, S i j ≤ t + δ)
    (hdiag : ∀ i, S i i ≤ ε) :
    let P := diagonalCompletion (trialOffDiagonal S good (t + δ + ε))
    SymmetricStochastic P ∧
      (∀ i j, addDiagonal S (fun _ => ε) i j = 0 → P i j = 0) ∧
      Matrix.trace P ≤ (goodᶜ.card : ℝ) +
        (2 * (Fintype.card ι : ℝ) * (δ + ε) + goodᶜ.card) / (t + δ + ε) := by
  refine ⟨trial_matrix_stochastic S hS hsym good hc (fun i hi => (hrowUpper i hi).trans (by linarith)),
    trial_matrix_supported_by_repair S hS good _ hε, ?_⟩
  have h := trial_diagonal_mass_bound S hS hcol good t δ ε (t + δ + ε) hc
    (by linarith) hrowLower hdiag
  convert! h using 1
  ring

end EllipticLaw
