module

public import EllipticLaw.Section4.BalancedEdgeFunctional

/-! # Algebraic consequences of the positive-height Dyson equations

The solution is explicit input to these finite algebra lemmas. Existence and
identification with a Brown potential are separate obligations.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dysonG (S : Profile ι) (v : ι → ℝ) (η : ℝ) (i : ι) : ℝ := η + ∑ j, S i j * v j

def dysonL (S : Profile ι) (u : ι → ℝ) (η : ℝ) (i : ι) : ℝ := η + ∑ j, S j i * u j

structure PositiveDysonSolution (S : Profile ι) (q : ι → ℝ) (η : ℝ) where
  u : ι → ℝ
  v : ι → ℝ
  u_pos : ∀ i, 0 < u i
  v_pos : ∀ i, 0 < v i
  u_eq : ∀ i, u i = dysonL S u η i / (q i + dysonG S v η i * dysonL S u η i)
  v_eq : ∀ i, v i = dysonG S v η i / (q i + dysonG S v η i * dysonL S u η i)

def PositiveDysonSolution.denominator {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) : ℝ := q i + dysonG S D.v η i * dysonL S D.u η i

theorem dysonG_pos {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {η : ℝ} (hη : 0 < η) (i : ι) : 0 < dysonG S v η i :=
  add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (hv j).le))

theorem dysonL_pos {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) {η : ℝ} (hη : 0 < η) (i : ι) : 0 < dysonL S u η i :=
  add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (hu j).le))

theorem PositiveDysonSolution.denominator_pos {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (i : ι) : 0 < D.denominator i :=
  add_pos (hq i) (mul_pos (dysonG_pos hS D.v_pos hη i) (dysonL_pos hS D.u_pos hη i))

theorem PositiveDysonSolution.g_div_v {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (i : ι) : dysonG S D.v η i / D.v i = D.denominator i := by
  have hv := D.v_eq i
  change D.v i = dysonG S D.v η i / D.denominator i at hv
  have hd := D.denominator_pos hS hq hη i
  apply (div_eq_iff (D.v_pos i).ne').mpr
  have hh := (eq_div_iff hd.ne').mp hv
  linarith

theorem PositiveDysonSolution.u_g {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    D.u i * dysonG S D.v η i =
      (dysonG S D.v η i * dysonL S D.u η i) / D.denominator i := by
  rw [D.u_eq i]
  change (dysonL S D.u η i / D.denominator i) * dysonG S D.v η i = _
  ring

def PositiveDysonSolution.finitePotential {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) : ℝ :=
  ∑ i, (Real.log (D.denominator i) - D.u i * (∑ j, S i j * D.v j))

end EllipticLaw.Section4
