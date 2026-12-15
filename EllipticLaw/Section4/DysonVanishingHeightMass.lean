module

public import EllipticLaw.Section4.DysonRawCompactness

/-! # Finite Dyson balance defects vanish without convergence of Green vectors -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dyson_height_green_mass_tendsto_zero (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hZero : Tendsto η atTop (nhds 0))
    (D : (n : ℕ) → PositiveDysonSolution S q (η n)) :
    (∀ i, Tendsto (fun n => η n * (D n).u i) atTop (nhds 0)) ∧
      ∀ i, Tendsto (fun n => η n * (D n).v i) atTop (nhds 0) := by
  let x := fun n : ℕ => Sum.elim (D n).u (D n).v
  have hx (n : ℕ) (i : ι ⊕ ι) : 0 ≤ x n i := by
    cases i with
    | inl i => exact (D n).u_pos i |>.le
    | inr i => exact (D n).v_pos i |>.le
  obtain ⟨B, hB⟩ := dyson_scaled_entropy_bounded S q hS hq
  have hEnt (n : ℕ) : η n * (∑ i : ι ⊕ ι, x n i * Real.log (x n i)) ≤ B := by
    simpa only [Fintype.sum_sum_type, x, Sum.elim_inl, Sum.elim_inr, mul_add] using! hB (η n) (hη n) (D n)
  have hTotal := finite_scaled_entropy_escape η (fun n => (hη n).le) hZero x hx B hEnt
  have hCoordinate (i : ι ⊕ ι) : Tendsto (fun n => η n * x n i) atTop (nhds 0) := by
    apply squeeze_zero (fun n => mul_nonneg (hη n).le (hx n i))
      (fun n => mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hx n j) (Finset.mem_univ i)) (hη n).le) hTotal
  exact ⟨fun i => hCoordinate (Sum.inl i), fun i => hCoordinate (Sum.inr i)⟩

end EllipticLaw.Section4
