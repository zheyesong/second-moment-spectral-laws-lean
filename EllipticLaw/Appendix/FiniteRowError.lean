module

public import EllipticLaw.Basic

/-! # Combining the five errors in a finite self-consistent row equation -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem finite_row_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a d : ℂ) (f k p e m : ι → ℂ)
    (hraw : a+(∑ j, f j)=d) (hk : ∀ j, k j=p j+e j)
    {A B C D E : ℝ}
    (hA : ‖∑ j ∈ Finset.univ.erase i, (f j+k j)‖ ≤ A)
    (hB : ‖f i‖ ≤ B) (hC : ‖p i‖ ≤ C)
    (hD : ‖∑ j ∈ Finset.univ.erase i, e j‖ ≤ D)
    (hE : ‖∑ j : ι, (m j - p j)‖ ≤ E) :
    ‖a-(∑ j : ι, m j)-d‖ ≤ A+B+C+D+E := by
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hp := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  have heq : a-(∑ j : ι, m j)-d =
      -((∑ j ∈ Finset.univ.erase i, (f j+k j))+f i+p i+
        (∑ j : ι, (m j - p j))-(∑ j ∈ Finset.univ.erase i, e j)) := by
    simp_rw [hk,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    linear_combination hraw+hf+hp
  rw [heq,norm_neg]
  have h1 := (norm_add_le _ _).trans (add_le_add hA hB)
  have h2 := (norm_add_le _ _).trans (add_le_add h1 hC)
  have h3 := (norm_add_le _ _).trans (add_le_add h2 hE)
  exact (norm_sub_le _ _).trans ((add_le_add h3 hD).trans_eq (by ring))

theorem stochastic_complex_profile_norm_bound {ι : Type*} [Fintype ι]
    {S : Profile ι} (hS : SymmetricStochastic S) (f : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ j, ‖f j‖ ≤ C) (i : ι) :
    ‖∑ j, (S i j:ℂ)*f j‖ ≤ C := by
  calc
    _ ≤ ∑ j, ‖(S i j:ℂ)*f j‖ := norm_sum_le _ _
    _ = ∑ j, S i j*‖f j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hS.nonneg i j)]
    _ ≤ ∑ j, S i j*C := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hf j) (hS.nonneg i j))
    _ = _ := by rw [← Finset.sum_mul,hS.row_sum,one_mul]

end EllipticLaw
