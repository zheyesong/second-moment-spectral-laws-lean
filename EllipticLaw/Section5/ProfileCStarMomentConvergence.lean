module

public import EllipticLaw.Section5.ProfileWordCStarEmbedding

/-! # Convergence of actual C-star word traces and finite word polynomials -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

theorem profileCStarWord_trace_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) (W : List ProfileStarLetter) :
    ∃ c : ℂ, Tendsto (fun n => fockNormalizedMatrixTrace (profileCStarWord (S.S n) (a n) W))
      atTop (nhds c) := by
  simpa only [profileCStarWord_trace_eq_vacuumMoment] using
    profileWordVacuumMoment_converges S a hMarked hSym W

abbrev ProfileWordPolynomial := List (ℂ × List ProfileStarLetter)

def profileWordPolynomialEval {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Profile ι) (a : ι → ℂ) (P : ProfileWordPolynomial) : FockProfileMatrixAlgebra ι :=
  (P.map (fun p => p.1 • profileCStarWord S a p.2)).sum

theorem profileWordPolynomial_trace_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) (P : ProfileWordPolynomial) :
    ∃ c : ℂ, Tendsto (fun n => fockNormalizedMatrixTrace
      (profileWordPolynomialEval (S.S n) (a n) P)) atTop (nhds c) := by
  induction P with
  | nil => exact ⟨0, by simpa [profileWordPolynomialEval] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))⟩
  | cons p P ih =>
    obtain ⟨c, hc⟩ := profileCStarWord_trace_converges S a hMarked hSym p.2
    obtain ⟨d, hd⟩ := ih
    refine ⟨p.1 * c + d, ?_⟩
    simpa only [profileWordPolynomialEval, List.map_cons, List.sum_cons, map_add,
      map_smul, smul_eq_mul] using (hc.const_mul p.1).add hd

end EllipticLaw.Section5
