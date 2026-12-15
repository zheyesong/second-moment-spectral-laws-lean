module

public import EllipticLaw.Appendix.ComplementPermanentAsymptotics
public import EllipticLaw.Appendix.RetainedSumLogLower
public import EllipticLaw.Appendix.DiagonalRepairAsymptotics

/-! # The Gaussian matching-partition lower rate from actual good subsets -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem repaired_matchingPartition_reindex {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Profile ι) (ε : ℝ) (τ z : ℂ) :
    matchingPartition (addDiagonal S (fun _ => ε)) τ z =
      ∑ J : Finset ι, permanentOn (addDiagonal S (fun _ => ε)) Jᶜ*‖matchingValue S τ J z‖^2 := by
  rw [matchingPartition_reindex_complement]
  simp only [matchingValue,matchingPolynomial_addDiagonal]

theorem repaired_matchingPartition_subset_pressure_lower
    (S : ProfileSequence) (p : unitInterval) (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : ℂ) (hz : z ∉ focalSegment ρ) :
    AsymptoticLower (fun n => Real.log (matchingPartition
      (addDiagonal (S.S n) (fun _ => S.epsilon n)) (ρ:ℂ) z)/(n+1:ℝ))
      (binaryEntropy p+(1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)+2*(p:ℝ)*semicirclePotential (ρ*p) z) := by
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [goodSubsetFamily_entropy_lower p hp hp1 S η hη,
    goodComplement_log_permanent_uniform S p hp1 η hη,
    goodSubset_matching_normalized_uniform S p hp hρ hρ1 z hz η hη,
    goodSubsetFamily_eventually_nonempty S p] with n hCount hPermJ hMatch hF
  classical
  let F := goodSubsetFamily (S.S n) p (subsetTolerance (S.epsilon n)) (subsetTolerance (S.epsilon n))
  let T := addDiagonal (S.S n) (fun _ => S.epsilon n)
  let w := fun J : Finset (Fin (n+1)) => permanentOn T Jᶜ*‖matchingValue (S.S n) (ρ:ℂ) J z‖^2
  let b := ((1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)+2*(p:ℝ)*semicirclePotential (ρ*p) z-3*η)*(n+1:ℝ)
  have hN : 0 < (n+1:ℝ) := by positivity
  have hT : ∀ i j, 0 ≤ T i j := addDiagonal_nonneg (S.S n) (S.stochastic n).nonneg _ (fun _ => (S.epsilon_nonneg n))
  have hDiag : ∀ i, 0 < T i i := by
    intro i
    change 0 < S.S n i i+if i = i then S.epsilon n else 0
    rw [ite_eq_left rfl]
    linarith [(S.stochastic n).nonneg i i,S.epsilon_pos n]
  have hRetain : ∀ J ∈ F, 0 < w J ∧ b ≤ Real.log (w J) := by
    intro J hJ
    have hPerPos := permanentOn_pos_of_diagonal_pos T hT hDiag Jᶜ
    have hMPos : 0 < ‖matchingValue (S.S n) (ρ:ℂ) J z‖ := norm_pos_iff.mpr
      (matchingValue_ne_zero_off_focalSegment (S.S n) (S.stochastic n).nonneg
        (S.stochastic n).symmetric (fun i => ((S.stochastic n).row_sum i).le) ρ hρ hz J)
    refine ⟨mul_pos hPerPos (sq_pos_of_pos hMPos),?_⟩
    have hLog : Real.log (w J) = Real.log (permanentOn T Jᶜ)+2*Real.log ‖matchingValue (S.S n) (ρ:ℂ) J z‖ := by
      rw [Real.log_mul hPerPos.ne' (sq_pos_of_pos hMPos).ne',Real.log_pow]
      norm_num only [Nat.cast_ofNat]
    have hMJ := (abs_lt.mp (hMatch J hJ)).1
    have hPJ := hPermJ J hJ
    have hBound : (1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)+2*(p:ℝ)*semicirclePotential (ρ*p) z-3*η ≤
        Real.log (w J)/(n+1:ℝ) := by
      rw [hLog]
      have hAlg : (Real.log (permanentOn T Jᶜ)+2*Real.log ‖matchingValue (S.S n) (ρ:ℂ) J z‖)/(n+1:ℝ) =
          Real.log (permanentOn T Jᶜ)/(n+1:ℝ)+2*(Real.log ‖matchingValue (S.S n) (ρ:ℂ) J z‖/(n+1:ℝ)) := by ring
      rw [hAlg]
      linarith
    exact (le_div_iff₀ hN).mp hBound
  have hSum := retained_sum_log_lower w
    (fun J => mul_nonneg (permanentOn_nonneg hT Jᶜ) (sq_nonneg _)) F hF b hRetain
  have hReindex := repaired_matchingPartition_reindex (S.S n) (S.epsilon n) (ρ:ℂ) z
  change matchingPartition T (ρ:ℂ) z = ∑ J, w J at hReindex
  rw [← hReindex] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum hN.le
  have hRate : Real.log (F.card:ℝ)/(n+1:ℝ)+
      ((1-(p:ℝ))*(Real.log (1-(p:ℝ))-1)+2*(p:ℝ)*semicirclePotential (ρ*p) z-3*η) ≤
      Real.log (matchingPartition T (ρ:ℂ) z)/(n+1:ℝ) := by
    convert hDiv using 1
    dsimp only [b]
    field_simp
  change binaryEntropy p-η ≤ Real.log (F.card:ℝ)/(n+1:ℝ) at hCount
  dsimp only [η] at hRate hCount
  linarith

end EllipticLaw
