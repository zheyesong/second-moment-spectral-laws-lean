module

public import EllipticLaw.Section4.FiniteEntropyEscape

/-! # Raw positive-height Dyson edge weights and their balance defects -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PositiveDysonSolution.rawEdge {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) : Profile ι := fun i j => S i j * D.u i * D.v j

def PositiveDysonSolution.fullMass {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) : ℝ := D.u i * dysonG S D.v η i

theorem PositiveDysonSolution.fullMass_pos {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hη : 0 < η) (i : ι) :
    0 < D.fullMass i := mul_pos (D.u_pos i) (dysonG_pos hS D.v_pos hη i)

theorem PositiveDysonSolution.fullMass_le_one {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : D.fullMass i ≤ 1 := by
  rw [PositiveDysonSolution.fullMass, D.u_g]
  exact (div_le_one (D.denominator_pos_nonneg hS hq hη i)).mpr (le_add_of_nonneg_left (hq i))

theorem PositiveDysonSolution.rawEdge_nonneg {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (i j : ι) : 0 ≤ D.rawEdge i j := by
  exact mul_nonneg (mul_nonneg (hS i j) (D.u_pos i).le) (D.v_pos j).le

theorem PositiveDysonSolution.rawEdge_le_one {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i j : ι) : D.rawEdge i j ≤ 1 := by
  exact (Finset.single_le_sum (fun k _ => D.rawEdge_nonneg hS i k) (Finset.mem_univ j)).trans
    (D.edge_row_mass_le_one hS hq hη i)

theorem PositiveDysonSolution.rawEdge_supported {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i j : ι) (hij : S i j = 0) : D.rawEdge i j = 0 := by
  simp only [PositiveDysonSolution.rawEdge, hij, zero_mul]

theorem PositiveDysonSolution.rawEdge_row {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) : (∑ j, D.rawEdge i j) + η * D.u i = D.fullMass i := by
  simp only [PositiveDysonSolution.rawEdge, PositiveDysonSolution.fullMass, dysonG, mul_add, Finset.mul_sum]
  have he : (∑ j, S i j * D.u i * D.v j) = ∑ j, D.u i * (S i j * D.v j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

theorem PositiveDysonSolution.rawEdge_column {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) : (∑ j, D.rawEdge j i) + η * D.v i = D.fullMass i := by
  have he : D.fullMass i = D.v i * dysonL S D.u η i := by
    rw [PositiveDysonSolution.fullMass, D.u_g, D.v_l]
  rw [he]
  simp only [PositiveDysonSolution.rawEdge, dysonL, mul_add, Finset.mul_sum]
  have ht : (∑ j, S j i * D.u j * D.v i) = ∑ j, D.v i * (S j i * D.u j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ht]
  ring

theorem PositiveDysonSolution.fullMass_eq_product {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    D.fullMass i = D.u i * D.v i * D.denominator i := by
  rw [PositiveDysonSolution.fullMass, D.v_eq]
  change D.u i * dysonG S D.v η i = D.u i * (dysonG S D.v η i / D.denominator i) * D.denominator i
  by_cases hd : D.denominator i = 0
  · have hu := D.u_eq i
    change D.u i = dysonL S D.u η i / D.denominator i at hu
    rw [hd, div_zero] at hu
    exact (ne_of_gt (D.u_pos i) hu).elim
  · field_simp

theorem PositiveDysonSolution.monomer_eq {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : 1 - D.fullMass i = q i / D.denominator i := by
  rw [PositiveDysonSolution.fullMass, D.u_g]
  have hd := D.denominator_pos_nonneg hS hq hη i
  unfold PositiveDysonSolution.denominator at hd ⊢
  field_simp [hd.ne'] <;> ring

end EllipticLaw.Section4
