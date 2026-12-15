module
public import EllipticLaw.Section4.FockSpatialVonNeumannTrace
public import EllipticLaw.Section4.CircularWickMoments

/-! # The standard circular joint law inside the concrete tracial von Neumann algebra

The circular family is specified by all joint star moments, using the usual
noncrossing circular Wick recursion. The concrete operators satisfy that law;
no circularity, freeness, Dyson equation or Brown measure is postulated.
-/
@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {κ : Type*} [DecidableEq κ]
variable {A : Type*} [Monoid A] [Star A]

def circularStarWord (c : κ → A) (W : List (κ × Bool)) : A :=
  (W.map (fun a => if a.2 then star (c a.1) else c a.1)).prod

def HasStandardCircularJointLaw (τ : A → ℂ) (c : κ → A) : Prop :=
  ∀ W : List (κ × Bool), τ (circularStarWord c W) = (circularWickCount W : ℂ)

def fockVonNeumannCircularGenerator (k : κ) : (fockCircularVonNeumannAlgebra κ).toStarSubalgebra :=
  fockCircularCStarToVonNeumann κ (fockCircularGenerator k)

theorem fockVonNeumannCircularGenerator_coe (k : κ) :
    (fockVonNeumannCircularGenerator k : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = fockCircular k := rfl

theorem circularStarWord_fockVonNeumann_coe (W : List (κ × Bool)) :
    (circularStarWord (A := (fockCircularVonNeumannAlgebra κ).toStarSubalgebra) (fockVonNeumannCircularGenerator (κ := κ)) W : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) =
      fockWordOperator W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [circularStarWord, List.map_cons, List.prod_cons]
    rcases a with ⟨k, b⟩
    cases b
    · change fockCircular k * (circularStarWord (A := (fockCircularVonNeumannAlgebra κ).toStarSubalgebra)
        (fockVonNeumannCircularGenerator (κ := κ)) W : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = _
      rw [ih, fockWordOperator_cons]
      rfl
    · change star (fockCircular k) * (circularStarWord (A := (fockCircularVonNeumannAlgebra κ).toStarSubalgebra)
        (fockVonNeumannCircularGenerator (κ := κ)) W : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = _
      rw [ih, fockWordOperator_cons]
      rfl

theorem fockVonNeumannCircular_standard_joint_law :
    HasStandardCircularJointLaw (fockCircularVonNeumannState κ) (fockVonNeumannCircularGenerator (κ := κ)) := by
  intro W
  change fockVacuumState (circularStarWord (A := (fockCircularVonNeumannAlgebra κ).toStarSubalgebra) (fockVonNeumannCircularGenerator (κ := κ)) W :
    CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = _
  rw [circularStarWord_fockVonNeumann_coe]
  exact fockCircular_joint_wick_moments W

end EllipticLaw.Section4
