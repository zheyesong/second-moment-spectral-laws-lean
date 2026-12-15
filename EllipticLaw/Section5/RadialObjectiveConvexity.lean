module

public import EllipticLaw.Section5.RadialVariationalObjective
public import EllipticLaw.Section5.LogarithmicRadialKernel
public import EllipticLaw.Section4.ExponentialPartitionConvexity

/-! # Convexity of the Lemma 5.4 objective along arbitrary logarithmic-coordinate lines -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radialVariationalActivity_pos (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {η : ℝ} (hη : 0 < η) (θ : ι → ℝ) (i : ι) :
    0 < radialVariationalActivity S η θ i := by
  unfold radialVariationalActivity
  exact div_pos (add_pos_of_pos_of_nonneg hη
    (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le))) (Real.exp_pos _)

theorem log_radialVariationalActivity_path (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {η : ℝ} (hη : 0 < η) (θ d : ι → ℝ) (i : ι) (t : ℝ) :
    Real.log (radialVariationalActivity S η (fun j => θ j + t * d j) i) =
      exponentialLogPartition
        (fun j : Option ι => match j with | none => η | some j => S i j * Real.exp (θ j))
        (fun j : Option ι => match j with | none => 0 | some j => d j) t - θ i - t * d i := by
  have hp : 0 < η + ∑ j, S i j * Real.exp (θ j + t * d j) :=
    add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le))
  rw [radialVariationalActivity, Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold exponentialLogPartition weightTotal exponentialWeights
  simp only [Fintype.sum_option, zero_mul, Real.exp_zero, mul_one, Real.exp_add]
  have he : (∑ j, S i j * (Real.exp (θ j) * Real.exp (t * d j))) =
      ∑ j, S i j * Real.exp (θ j) * Real.exp (d j * t) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm t (d j)]
    ring
  rw [he]
  ring

theorem log_radialVariationalActivity_path_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {η : ℝ} (hη : 0 < η) (θ d : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun t => Real.log (radialVariationalActivity S η (fun j => θ j + t * d j) i)) := by
  let c : Option ι → ℝ := fun j => match j with | none => η | some j => S i j * Real.exp (θ j)
  let k : Option ι → ℝ := fun j => match j with | none => 0 | some j => d j
  have hc (j : Option ι) : 0 ≤ c j := by
    cases j with
    | none => exact hη.le
    | some j => exact mul_nonneg (hS i j) (Real.exp_pos _).le
  have hP := exponentialLogPartition_convex c k hc ⟨none, hη⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, log_radialVariationalActivity_path S hS hη θ d i]
  have hp := hP.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  change exponentialLogPartition c k (a * x + b * y) - θ i - (a * x + b * y) * d i ≤
    a * (exponentialLogPartition c k x - θ i - x * d i) +
    b * (exponentialLogPartition c k y - θ i - y * d i)
  change exponentialLogPartition c k (a * x + b * y) ≤
    a * exponentialLogPartition c k x + b * exponentialLogPartition c k y at hp
  linear_combination hp + θ i * hab

theorem radialVariationalKernel_path_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) (θ d : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun t =>
      radialVariationalKernel (radialVariationalActivity S η (fun j => θ j + t * d j) i) q) := by
  let f := fun t => Real.log (radialVariationalActivity S η (fun j => θ j + t * d j) i)
  have hf := log_radialVariationalActivity_path_convex S hS hη θ d i
  have hh := (logarithmicRadialKernel_convex hq).2
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hi (t : ℝ) : radialVariationalKernel
      (radialVariationalActivity S η (fun j => θ j + t * d j) i) q = logarithmicRadialKernel q (f t) := by
    rw [logarithmicRadialKernel_eq hq, Real.exp_log (radialVariationalActivity_pos S hS hη _ i)]
  simp only [smul_eq_mul, hi]
  exact ((logarithmicRadialKernel_monotone hq) (hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)).trans
    (hh (Set.mem_univ (f x)) (Set.mem_univ (f y)) ha hb hab)

theorem radialVariationalObjective_path_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) (θ d : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun t => radialVariationalObjective S η q (fun j => θ j + t * d j)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hi (i : ι) :
      radialVariationalKernel (radialVariationalActivity S η (fun j => θ j + (a * x + b * y) * d j) i) q +
        η * Real.exp (θ i + (a * x + b * y) * d i) ≤
      a * (radialVariationalKernel (radialVariationalActivity S η (fun j => θ j + x * d j) i) q +
        η * Real.exp (θ i + x * d i)) +
      b * (radialVariationalKernel (radialVariationalActivity S η (fun j => θ j + y * d j) i) q +
        η * Real.exp (θ i + y * d i)) := by
    have hk := (radialVariationalKernel_path_convex S hS hη hq θ d i).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have he : θ i + (a * x + b * y) * d i = a * (θ i + x * d i) + b * (θ i + y * d i) := by
      linear_combination -θ i * hab
    have hx := (convexOn_exp.2 (Set.mem_univ (θ i + x * d i))
      (Set.mem_univ (θ i + y * d i)) ha hb hab)
    simp only [smul_eq_mul] at hk hx
    rw [← he] at hx
    nlinarith [mul_le_mul_of_nonneg_left hx hη.le]
  simpa only [radialVariationalObjective, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end EllipticLaw.Section5
