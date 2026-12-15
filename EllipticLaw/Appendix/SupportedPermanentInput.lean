module

public import EllipticLaw.Appendix.InducedTrial
public import EllipticLaw.Appendix.CoarseTrialPermanent

/-! # Supported permanent inequalities and the proved trial estimate

This is a proposition supplied as a hypothesis in the subsequent reduction.
It is not introduced as an axiom and has no asserted proof. It is the stronger supported
entropy bound used in Appendix A.2 (Gurvits, arXiv:1106.2844, Theorem 2.2).
The pressure proof uses the final unconditional trial estimate below, derived
from the proved coarser capacity inequality; the stronger hypothesis is unnecessary.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def SupportedPermanentLower : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (T Q : Profile ι),
    (∀ i j, 0 ≤ T i j) → SymmetricStochastic Q →
    (∀ i j, T i j = 0 → Q i j = 0) →
    permanentEntropyFunctional T Q ≤ Real.log (Matrix.permanent T)

theorem permanentOn_pos_of_diagonal_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (hDiag : ∀ i, 0 < S i i) (I : Finset ι) :
    0 < permanentOn S I := by
  have hp : 0 < ∏ i : I, S i i := Finset.prod_pos (fun i _ => hDiag i)
  have hs : (∏ i : I, S i i) ≤ permanentOn S I := by
    unfold permanentOn Matrix.permanent
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun σ : Equiv.Perm I => ∏ i : I, S (σ i) i)
      (fun σ _ => Finset.prod_nonneg (fun i _ => hS (σ i) i)) (Finset.mem_univ (1 : Equiv.Perm I))
    simpa only [Equiv.Perm.one_apply] using hh
  exact hp.trans_le hs

theorem permanentOn_addDiagonal_induced {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (ε : ℝ) (I : Finset ι) :
    permanentOn (addDiagonal S (fun _ => ε)) I =
      Matrix.permanent (addDiagonal (inducedProfile S I) (fun _ => ε)) := by
  unfold permanentOn
  congr 1
  ext i j
  simp only [addDiagonal,inducedProfile,Subtype.ext_iff]

set_option maxHeartbeats 1000000 in
theorem inducedTrial_log_permanent_lower_of_supported (hPerm : SupportedPermanentLower)
    {ι : Type} [Fintype ι] [LinearOrder ι] (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε : ℝ) (hε : 0 < ε) (hc : 0 < t+δ+ε) (I : Finset ι) :
    Matrix.trace (inducedTrial S t δ ε I)*(Real.log ε-1)+
      ((I.card:ℝ)-Matrix.trace (inducedTrial S t δ ε I))*(Real.log (t+δ+ε)-1) ≤
      Real.log (permanentOn (addDiagonal S (fun _ => ε)) I) := by
  have hBound := hPerm (addDiagonal (inducedProfile S I) (fun _ => ε)) (inducedTrial S t δ ε I)
    (addDiagonal_nonneg (inducedProfile S I) (inducedProfile_nonneg S hS.nonneg I) (fun _ => ε) (fun _ => hε.le))
    (inducedTrial_stochastic S hS t δ ε hε.le hc I)
    (inducedTrial_supported S hS.nonneg t δ ε hε I)
  have hEnt := inducedTrial_entropy_lower S hS t δ ε hε hc I
  rw [permanentOn_addDiagonal_induced S ε I]
  exact hEnt.trans hBound

set_option maxHeartbeats 1000000 in
theorem inducedTrial_log_permanent_lower
    {ι : Type} [Fintype ι] [LinearOrder ι] (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε : ℝ) (hε : 0 < ε) (hc : 0 < t+δ+ε) (I : Finset ι) :
    Matrix.trace (inducedTrial S t δ ε I)*(Real.log ε-1)+
      ((I.card:ℝ)-Matrix.trace (inducedTrial S t δ ε I))*(Real.log (t+δ+ε)-1) ≤
      Real.log (permanentOn (addDiagonal S (fun _ => ε)) I) := by
  have hBound := supported_coarse_permanent_lower
    (addDiagonal (inducedProfile S I) (fun _ => ε)) (inducedTrial S t δ ε I)
    (addDiagonal_nonneg (inducedProfile S I) (inducedProfile_nonneg S hS.nonneg I)
      (fun _ => ε) (fun _ => hε.le))
    (inducedTrial_stochastic S hS t δ ε hε.le hc I)
    (inducedTrial_supported S hS.nonneg t δ ε hε I)
  have hEnt := inducedTrial_coarse_entropy_lower S hS t δ ε hε hc I
  rw [permanentOn_addDiagonal_induced S ε I]
  exact hEnt.trans hBound

end EllipticLaw
