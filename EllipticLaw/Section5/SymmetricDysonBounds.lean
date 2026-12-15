module

public import EllipticLaw.Section4.DysonTranspose

/-! # The symmetric Dyson estimate used in the marked-tree criterion

Positive-height uniqueness identifies the two vectors immediately. This avoids
introducing a separate spectral-radius argument for the same conclusion.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem symmetric_dysonG_eq_dysonL {S : Profile ι}
    (hSym : ∀ i j, S i j = S j i) (w : ι → ℝ) (η : ℝ) (i : ι) :
    dysonG S w η i = dysonL S w η i := by
  unfold dysonG dysonL
  congr 1
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun x => x * w j) (hSym i j))

theorem symmetric_dyson_vectors_eq {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) (hSym : ∀ i j, S i j = S j i) :
    D.u = D.v := by
  let E : PositiveDysonSolution S q η := {
    u := D.v
    v := D.u
    u_pos := D.v_pos
    v_pos := D.u_pos
    u_eq := fun i => by
      simpa only [← symmetric_dysonG_eq_dysonL hSym, mul_comm] using D.v_eq i
    v_eq := fun i => by
      simpa only [← symmetric_dysonG_eq_dysonL hSym, mul_comm] using D.u_eq i }
  have hE := D.unique E hS hq hη
  exact congrArg PositiveDysonSolution.u hE

theorem symmetric_dyson_pointwise_bound {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) (hSym : ∀ i j, S i j = S j i)
    (i : ι) {r : ℝ} (hr : 0 < r) (hqi : q i = r ^ 2) :
    D.u i ≤ 1 / (2 * r) ∧ D.v i ≤ 1 / (2 * r) := by
  have huv := symmetric_dyson_vectors_eq D hS hq hη hSym
  have hl : dysonL S D.u η i = dysonG S D.v η i := by
    rw [huv, symmetric_dysonG_eq_dysonL hSym]
  have hg := dysonG_pos hS D.v_pos hη i
  have hd : 0 < r ^ 2 + dysonG S D.v η i ^ 2 := by positivity
  have hu : D.u i = dysonG S D.v η i / (r ^ 2 + dysonG S D.v η i ^ 2) := by
    rw [D.u_eq, hl, hqi]
    ring
  have hb : D.u i ≤ 1 / (2 * r) := by
    rw [hu]
    apply (div_le_div_iff₀ hd (by positivity : 0 < 2 * r)).mpr
    nlinarith [sq_nonneg (dysonG S D.v η i - r)]
  exact ⟨hb, by simpa only [← huv] using hb⟩

theorem symmetric_diagonal_dyson_pointwise_bound {S : Profile ι} (a : ι → ℂ) (z : ℂ)
    {η : ℝ} (D : PositiveDysonSolution S (diagonalActivity a z) η)
    (hS : ∀ i j, 0 ≤ S i j) (hη : 0 < η) (hSym : ∀ i j, S i j = S j i)
    (i : ι) (hz : z ≠ a i) :
    D.u i ≤ 1 / (2 * ‖z - a i‖) ∧ D.v i ≤ 1 / (2 * ‖z - a i‖) :=
  symmetric_dyson_pointwise_bound D hS (fun j => sq_nonneg ‖z - a j‖)
    hη hSym i (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) rfl

end EllipticLaw.Section5
