module

public import EllipticLaw.Section4.LogReciprocalContraction
public import Mathlib.Topology.MetricSpace.Contracting

/-! # A strict logarithmic contraction for arbitrary finite variance profiles -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dysonLogG (S : Profile ι) (η : ℝ) (a : Bool × ι → ℝ) (i : ι) : ℝ :=
  dampedLogSum η (fun j => S i j) (fun j => a (true, j))

def dysonLogL (S : Profile ι) (η : ℝ) (a : Bool × ι → ℝ) (i : ι) : ℝ :=
  dampedLogSum η (fun j => S j i) (fun j => a (false, j))

def dysonLogMap (S : Profile ι) (q : ι → ℝ) (η : ℝ) (a : Bool × ι → ℝ) : Bool × ι → ℝ :=
  fun p => if p.1 then logReciprocalUpdate (q p.2) (dysonLogL S η a p.2) (dysonLogG S η a p.2)
    else logReciprocalUpdate (q p.2) (dysonLogG S η a p.2) (dysonLogL S η a p.2)

def dysonLogBoxSet (ι : Type*) (η : ℝ) : Set (Bool × ι → ℝ) := {a | ∀ p, a p ≤ -Real.log η}

def dysonProfileMass (S : Profile ι) : ℝ := ∑ i, ∑ j, S i j

theorem dysonProfileMass_nonneg (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) : 0 ≤ dysonProfileMass S :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hS i j))

theorem dysonProfileMass_row (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (i : ι) :
    (∑ j, S i j) ≤ dysonProfileMass S :=
  Finset.single_le_sum (s := Finset.univ)
    (fun k _ => Finset.sum_nonneg (fun j _ => hS k j)) (Finset.mem_univ i)

theorem dysonProfileMass_column (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (j : ι) :
    (∑ i, S i j) ≤ dysonProfileMass S := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (s := Finset.univ) (fun k _ => hS i k) (Finset.mem_univ j)

theorem dysonLogBoxSet_closed (η : ℝ) : IsClosed (dysonLogBoxSet ι η) := by
  have he : dysonLogBoxSet ι η = ⋂ p : Bool × ι, {a : Bool × ι → ℝ | a p ≤ -Real.log η} := by
    ext a
    simp only [dysonLogBoxSet, Set.mem_setOf_eq, Set.mem_iInter]
  rw [he]
  exact isClosed_iInter (fun p => isClosed_le (continuous_apply p) continuous_const)

theorem dysonLogMap_mem (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) (a : Bool × ι → ℝ) :
    dysonLogMap S q η a ∈ dysonLogBoxSet ι η := by
  rintro ⟨c, i⟩
  have hG : 0 ≤ ∑ j, S i j * Real.exp (a (true, j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le)
  have hL : 0 ≤ ∑ j, S j i * Real.exp (a (false, j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (Real.exp_pos _).le)
  cases c
  · exact logReciprocalUpdate_le_neg_log (hq i) (by linarith : 0 < η + ∑ j, S i j * Real.exp (a (true, j)))
      (by linarith : 0 < η + ∑ j, S j i * Real.exp (a (false, j))) hη (by linarith)
  · exact logReciprocalUpdate_le_neg_log (hq i) (by linarith : 0 < η + ∑ j, S j i * Real.exp (a (false, j)))
      (by linarith : 0 < η + ∑ j, S i j * Real.exp (a (true, j))) hη (by linarith)

theorem dysonLogMap_dist_bound (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) (a b : Bool × ι → ℝ)
    (ha : a ∈ dysonLogBoxSet ι η) (hb : b ∈ dysonLogBoxSet ι η) :
    dist (dysonLogMap S q η a) (dysonLogMap S q η b) ≤
      dampedLogFactor η (dysonProfileMass S) (-Real.log η) * dist a b := by
  have hM := dysonProfileMass_nonneg S hS
  have hG (i : ι) : |dysonLogG S η a i - dysonLogG S η b i| ≤
      dampedLogFactor η (dysonProfileMass S) (-Real.log η) * dist a b := by
    apply dampedLogSum_lipschitz (fun j => S i j) (fun j => b (true, j)) (fun j => a (true, j))
      (hS i) hη hM (dysonProfileMass_row S hS i) (fun j => hb _) (fun j => ha _) dist_nonneg
    intro j
    exact dist_le_pi_dist a b (true, j)
  have hL (i : ι) : |dysonLogL S η a i - dysonLogL S η b i| ≤
      dampedLogFactor η (dysonProfileMass S) (-Real.log η) * dist a b := by
    apply dampedLogSum_lipschitz (fun j => S j i) (fun j => b (false, j)) (fun j => a (false, j))
      (fun j => hS j i) hη hM (dysonProfileMass_column S hS i) (fun j => hb _) (fun j => ha _) dist_nonneg
    intro j
    exact dist_le_pi_dist a b (false, j)
  apply (dist_pi_le_iff (mul_nonneg (dampedLogFactor_nonneg hη hM) dist_nonneg)).mpr
  rintro ⟨c, i⟩
  cases c
  · exact logReciprocalUpdate_lipschitz (hq i) (hG i) (hL i)
  · exact logReciprocalUpdate_lipschitz (hq i) (hL i) (hG i)

end EllipticLaw.Section4
