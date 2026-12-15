module

public import EllipticLaw.Section4.DysonSmoothPaths
public import EllipticLaw.Section4.DysonDifferentialIdentity

/-! # The derivative of the constructed finite Dyson potential along smooth paths -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finiteDysonPotential_hasDerivAt_path (S : ℝ → Profile ι) (q : ℝ → ι → ℝ) (η : ℝ → ℝ)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t)
    {t : ℝ} (hS : ContDiffAt ℝ 1 S t) (hq : ContDiffAt ℝ 1 q t) (hη : ContDiffAt ℝ 1 η t)
    (T : Profile ι) (dq : ι → ℝ) (dη : ℝ)
    (hSd : ∀ i j, HasDerivAt (fun s => S s i j) (T i j) t)
    (hqd : ∀ i, HasDerivAt (fun s => q s i) (dq i) t) (hηd : HasDerivAt η dη t) :
    let D := canonicalPositiveDysonSolution (S t) (q t) (hS0 t) (hq0 t) (hη0 t)
    HasDerivAt (fun s => finiteDysonPotential (S s) (q s) (hS0 s) (hq0 s) (hη0 s))
      ((∑ i, dq i / D.denominator i) + (∑ i, ∑ j, D.u i * D.v j * T i j) +
        dη * ∑ i, (D.u i + D.v i)) t := by
  intro D₀
  let D := fun s => canonicalPositiveDysonSolution (S s) (q s) (hS0 s) (hq0 s) (hη0 s)
  let du := fun i => deriv (fun s => (D s).u i) t
  let dv := fun i => deriv (fun s => (D s).v i) t
  have hu (i : ι) : HasDerivAt (fun s => (D s).u i) (du i) t :=
    ((canonicalDysonU_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη i).differentiableAt (by norm_num)).hasDerivAt
  have hv (i : ι) : HasDerivAt (fun s => (D s).v i) (dv i) t :=
    ((canonicalDysonV_contDiffAt_path S q η hS0 hq0 hη0 hS hq hη i).differentiableAt (by norm_num)).hasDerivAt
  have hsv (i : ι) : HasDerivAt (fun s => ∑ j, S s i j * (D s).v j)
      ((∑ j, T i j * D₀.v j) + ∑ j, S t i j * dv j) t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hSd i j).mul (hv j))
    change HasDerivAt (fun s => ∑ j, S s i j * (D s).v j)
      (∑ j, (T i j * D₀.v j + S t i j * dv j)) t at hh
    simpa only [Finset.sum_add_distrib] using hh
  have hsu (i : ι) : HasDerivAt (fun s => ∑ j, S s j i * (D s).u j)
      ((∑ j, T j i * D₀.u j) + ∑ j, S t j i * du j) t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hSd j i).mul (hu j))
    change HasDerivAt (fun s => ∑ j, S s j i * (D s).u j)
      (∑ j, (T j i * D₀.u j + S t j i * du j)) t at hh
    simpa only [Finset.sum_add_distrib] using hh
  have hg (i : ι) : HasDerivAt (fun s => dysonG (S s) (D s).v (η s) i)
      (dη + (∑ j, T i j * D₀.v j) + ∑ j, S t i j * dv j) t := by
    convert hηd.add (hsv i) using 1 <;> (first | rfl | ring)
  have hl (i : ι) : HasDerivAt (fun s => dysonL (S s) (D s).u (η s) i)
      (dη + (∑ j, T j i * D₀.u j) + ∑ j, S t j i * du j) t := by
    convert hηd.add (hsu i) using 1 <;> (first | rfl | ring)
  have hrow (i : ι) : HasDerivAt
      (fun s => Real.log ((D s).denominator i) - (D s).u i * (∑ j, S s i j * (D s).v j))
      (((dq i +
        (dη + (∑ j, T i j * D₀.v j) + (∑ j, S t i j * dv j)) * dysonL (S t) D₀.u (η t) i +
        dysonG (S t) D₀.v (η t) i * (dη + (∑ j, T j i * D₀.u j) + (∑ j, S t j i * du j))) / D₀.denominator i) -
        du i * (∑ j, S t i j * D₀.v j) -
        D₀.u i * ((∑ j, T i j * D₀.v j) + (∑ j, S t i j * dv j))) t := by
    have hd := ((hqd i).add ((hg i).mul (hl i))).log
      ((D t).denominator_pos_nonneg (hS0 t) (hq0 t) (hη0 t) i).ne'
    have hh := hd.sub ((hu i).mul (hsv i))
    change HasDerivAt
      (fun s => Real.log ((D s).denominator i) - (D s).u i * (∑ j, S s i j * (D s).v j))
      ((dq i + ((dη + (∑ j, T i j * D₀.v j) + (∑ j, S t i j * dv j)) * dysonL (S t) D₀.u (η t) i +
        dysonG (S t) D₀.v (η t) i * (dη + (∑ j, T j i * D₀.u j) + (∑ j, S t j i * du j)))) / D₀.denominator i -
        (du i * (∑ j, S t i j * D₀.v j) + D₀.u i * ((∑ j, T i j * D₀.v j) + (∑ j, S t i j * dv j)))) t at hh
    convert hh using 1 <;> (first | rfl | ring)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hrow i)
  rw [D₀.differential_identity T dq du dv dη] at hh
  exact hh

end EllipticLaw.Section4
