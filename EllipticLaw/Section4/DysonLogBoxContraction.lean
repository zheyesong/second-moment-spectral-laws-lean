module

public import EllipticLaw.Section4.PositiveDysonUniqueness

/-! # Logarithmic contraction on an arbitrary common upper box -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dysonLogMap_dist_bound_of_upper (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) {η B : ℝ} (hη : 0 < η) (a b : Bool × ι → ℝ)
    (ha : ∀ p, a p ≤ B) (hb : ∀ p, b p ≤ B) :
    dist (dysonLogMap S q η a) (dysonLogMap S q η b) ≤
      dampedLogFactor η (dysonProfileMass S) B * dist a b := by
  have hM := dysonProfileMass_nonneg S hS
  have hG (i : ι) : |dysonLogG S η a i - dysonLogG S η b i| ≤
      dampedLogFactor η (dysonProfileMass S) B * dist a b := by
    apply dampedLogSum_lipschitz (fun j => S i j) (fun j => b (true, j)) (fun j => a (true, j))
      (hS i) hη hM (dysonProfileMass_row S hS i) (fun j => hb _) (fun j => ha _) dist_nonneg
    intro j
    exact dist_le_pi_dist a b (true, j)
  have hL (i : ι) : |dysonLogL S η a i - dysonLogL S η b i| ≤
      dampedLogFactor η (dysonProfileMass S) B * dist a b := by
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
