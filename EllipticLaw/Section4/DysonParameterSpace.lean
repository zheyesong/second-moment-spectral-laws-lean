module

public import EllipticLaw.Section4.PositiveDysonUniqueness

/-! # The natural parameter space for nonnegative profiles and activities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable (ι : Type*) [Fintype ι]

abbrev DysonParameterSpace := {p : Profile ι × (ι → ℝ) × ℝ //
  (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i, 0 ≤ p.2.1 i) ∧ 0 < p.2.2}

variable {ι}

def DysonParameterSpace.profile (p : DysonParameterSpace ι) : Profile ι := p.val.1
def DysonParameterSpace.activities (p : DysonParameterSpace ι) : ι → ℝ := p.val.2.1
def DysonParameterSpace.height (p : DysonParameterSpace ι) : ℝ := p.val.2.2

theorem DysonParameterSpace.profile_nonneg (p : DysonParameterSpace ι) : ∀ i j, 0 ≤ p.profile i j := p.property.1
theorem DysonParameterSpace.activities_nonneg (p : DysonParameterSpace ι) : ∀ i, 0 ≤ p.activities i := p.property.2.1
theorem DysonParameterSpace.height_pos (p : DysonParameterSpace ι) : 0 < p.height := p.property.2.2

theorem dysonParameter_profile_continuous : Continuous (DysonParameterSpace.profile (ι := ι)) :=
  continuous_fst.comp continuous_subtype_val

theorem dysonParameter_activity_continuous : Continuous (DysonParameterSpace.activities (ι := ι)) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem dysonParameter_height_continuous : Continuous (DysonParameterSpace.height (ι := ι)) :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

variable [DecidableEq ι]

def DysonParameterSpace.solution (p : DysonParameterSpace ι) : PositiveDysonSolution p.profile p.activities p.height :=
  canonicalPositiveDysonSolution p.profile p.activities p.profile_nonneg p.activities_nonneg p.height_pos

def DysonParameterSpace.logs (p : DysonParameterSpace ι) : Bool × ι → ℝ := p.solution.logCoordinates

theorem DysonParameterSpace.logs_fixed (p : DysonParameterSpace ι) :
    dysonLogMap p.profile p.activities p.height p.logs = p.logs :=
  p.solution.logCoordinates_fixed p.profile_nonneg p.activities_nonneg p.height_pos

theorem DysonParameterSpace.logs_upper (p : DysonParameterSpace ι) (a : Bool × ι) :
    p.logs a ≤ -Real.log p.height :=
  p.solution.logCoordinates_mem p.profile_nonneg p.activities_nonneg p.height_pos a

end EllipticLaw.Section4
