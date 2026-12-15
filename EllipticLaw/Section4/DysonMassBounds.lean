module

public import EllipticLaw.Section4.PositiveDysonUniqueness

/-! # Bilinear mass identities and finite Dyson bounds -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_bilinear_transpose (S : Profile ι) (u v : ι → ℝ) :
    (∑ i, u i * (∑ j, S i j * v j)) = ∑ j, v j * (∑ i, S i j * u i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem PositiveDysonSolution.equal_total_mass {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hη : 0 < η) : (∑ i, D.u i) = ∑ i, D.v i := by
  have he (i : ι) : D.u i * dysonG S D.v η i = D.v i * dysonL S D.u η i := by
    rw [D.u_g, D.v_l]
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => he i)
  simp only [dysonG, dysonL, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    profile_bilinear_transpose S D.u D.v] at hh
  nlinarith

theorem PositiveDysonSolution.edge_row_mass_le_one {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : (∑ j, S i j * D.u i * D.v j) ≤ 1 := by
  have hd := D.denominator_pos_nonneg hS hq hη i
  have hg : D.u i * dysonG S D.v η i ≤ 1 := by
    rw [D.u_g]
    exact (div_le_one hd).mpr (le_add_of_nonneg_left (hq i))
  have he : (∑ j, S i j * D.u i * D.v j) = D.u i * (∑ j, S i j * D.v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold dysonG at hg
  nlinarith [D.u_pos i]

theorem PositiveDysonSolution.g_upper {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : dysonG S D.v η i ≤ η + (∑ j, S i j) / η := by
  unfold dysonG
  apply add_le_add le_rfl
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_left (D.v_le_inv_height hS hq hη j) (hS i j)
  simpa only [mul_one_div] using hh

theorem PositiveDysonSolution.l_upper {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : dysonL S D.u η i ≤ η + (∑ j, S j i) / η := by
  unfold dysonL
  apply add_le_add le_rfl
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_left (D.u_le_inv_height hS hq hη j) (hS j i)
  simpa only [mul_one_div] using hh

theorem PositiveDysonSolution.bilinear_mass_upper {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) :
    (∑ i, D.u i * (∑ j, S i j * D.v j)) ≤ dysonProfileMass S / η ^ 2 := by
  have he : (∑ i, D.u i * (∑ j, S i j * D.v j)) = ∑ i, ∑ j, S i j * (D.u i * D.v j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold dysonProfileMass
  simp only [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul (D.u_le_inv_height hS hq hη i) (D.v_le_inv_height hS hq hη j)
    (D.v_pos j).le (by positivity : 0 ≤ 1 / η)
  have ht := mul_le_mul_of_nonneg_left hh (hS i j)
  have he' : S i j * (1 / η * (1 / η)) = S i j / η ^ 2 := by ring
  exact ht.trans_eq he'

end EllipticLaw.Section4
