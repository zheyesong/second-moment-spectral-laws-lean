module

public import EllipticLaw.Section4.DysonSmoothBranch
public import EllipticLaw.Section4.CanonicalDysonPotential

/-! # Smooth parameter paths for the actual finite Green vectors -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem canonicalDysonU_contDiffAt_path (S : X → Profile ι) (q : X → ι → ℝ) (η : X → ℝ)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t)
    {t : X} (hS : ContDiffAt ℝ 1 S t) (hq : ContDiffAt ℝ 1 q t) (hη : ContDiffAt ℝ 1 η t) (i : ι) :
    ContDiffAt ℝ 1 (fun x => (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).u i) t := by
  have hl := canonicalDysonLogs_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη
  have hh := (contDiffAt_pi.mp hl (false, i)).exp
  have he : (fun x => Real.exp ((canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).logCoordinates (false, i))) =
      fun x => (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).u i := by
    funext x
    exact Real.exp_log ((canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).u_pos i)
  rwa [he] at hh

theorem canonicalDysonV_contDiffAt_path (S : X → Profile ι) (q : X → ι → ℝ) (η : X → ℝ)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t)
    {t : X} (hS : ContDiffAt ℝ 1 S t) (hq : ContDiffAt ℝ 1 q t) (hη : ContDiffAt ℝ 1 η t) (i : ι) :
    ContDiffAt ℝ 1 (fun x => (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).v i) t := by
  have hl := canonicalDysonLogs_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη
  have hh := (contDiffAt_pi.mp hl (true, i)).exp
  have he : (fun x => Real.exp ((canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).logCoordinates (true, i))) =
      fun x => (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).v i := by
    funext x
    exact Real.exp_log ((canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).v_pos i)
  rwa [he] at hh

theorem finiteDysonPotential_contDiffAt_path (S : X → Profile ι) (q : X → ι → ℝ) (η : X → ℝ)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t)
    {t : X} (hS : ContDiffAt ℝ 1 S t) (hq : ContDiffAt ℝ 1 q t) (hη : ContDiffAt ℝ 1 η t) :
    ContDiffAt ℝ 1 (fun x => finiteDysonPotential (S x) (q x) (hS0 x) (hq0 x) (hη0 x)) t := by
  let D := fun x => canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)
  have hu (i : ι) : ContDiffAt ℝ 1 (fun x => (D x).u i) t := canonicalDysonU_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη i
  have hv (i : ι) : ContDiffAt ℝ 1 (fun x => (D x).v i) t := canonicalDysonV_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη i
  have hs (i j : ι) : ContDiffAt ℝ 1 (fun x => S x i j) t := contDiffAt_pi.mp (contDiffAt_pi.mp hS i) j
  have hg (i : ι) : ContDiffAt ℝ 1 (fun x => dysonG (S x) (D x).v (η x) i) t :=
    hη.add (ContDiffAt.sum (fun j _ => (hs i j).mul (hv j)))
  have hl (i : ι) : ContDiffAt ℝ 1 (fun x => dysonL (S x) (D x).u (η x) i) t :=
    hη.add (ContDiffAt.sum (fun j _ => (hs j i).mul (hu j)))
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sub
  · apply ContDiffAt.log
    · exact (contDiffAt_pi.mp hq i).add ((hg i).mul (hl i))
    · exact ((D t).denominator_pos_nonneg (hS0 t) (hq0 t) (hη0 t) i).ne'
  · exact (hu i).mul (ContDiffAt.sum (fun j _ => (hs i j).mul (hv j)))

end EllipticLaw.Section4
