module

public import EllipticLaw.Section4.FockPotentialHeightDerivative
public import EllipticLaw.Section4.DysonPotentialDerivative
public import EllipticLaw.Section4.DysonInfinityBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Equality of the actual regularized operator trace-log and finite Dyson formula -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise
open Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finiteDysonPotential_exp_hasDerivAt (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (t : ℝ) :
    HasDerivAt (fun x => finiteDysonPotential S q hS hq (Real.exp_pos x))
      (2 * Real.exp t * ∑ i, (canonicalPositiveDysonSolution S q hS hq (Real.exp_pos t)).u i) t := by
  let D := canonicalPositiveDysonSolution S q hS hq (Real.exp_pos t)
  have h := finiteDysonPotential_hasDerivAt_path (fun _ => S) (fun _ => q) Real.exp
    (fun _ => hS) (fun _ => hq) Real.exp_pos contDiffAt_const contDiffAt_const
    Real.contDiff_exp.contDiffAt (fun _ _ => 0) (fun _ => 0) (Real.exp t)
    (fun i j => hasDerivAt_const t (S i j)) (fun i => hasDerivAt_const t (q i))
    (Real.hasDerivAt_exp t)
  simp only [zero_div, Finset.sum_const_zero, mul_zero, zero_add, add_zero,
    Finset.sum_add_distrib] at h
  rw [← (canonicalPositiveDysonSolution S q hS hq (Real.exp_pos t)).equal_total_mass (Real.exp_pos t)] at h
  convert h using 1 <;> (first | rfl | ring)

variable [Nonempty ι]

/-- The potential on the left is the literal CFC trace-log of the concrete
circular Fock matrix. The formula on the right was constructed independently
from the unique positive vector Dyson solution. Their equality is proved here. -/
theorem fockRegularizedLogPotential_eq_finiteDysonPotential
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    {η : ℝ} (hη : 0 < η) :
    fockRegularizedLogPotential S a η z =
      finiteDysonPotential S (fun i => Complex.normSq (a i - z)) hS
        (fun i => Complex.normSq_nonneg _) hη / (2 * (Fintype.card ι : ℝ)) := by
  let q : ι → ℝ := fun i => Complex.normSq (a i - z)
  have hq : ∀ i, 0 ≤ q i := fun i => Complex.normSq_nonneg _
  let N : ℝ := Fintype.card ι
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F : ℝ → ℝ := fun t => fockRegularizedLogPotential S a (Real.exp t) z
  let D : ℝ → ℝ := fun t => finiteDysonPotential S q hS hq (Real.exp_pos t) / (2 * N)
  let r : ℝ → ℝ := fun t => N⁻¹ * (∑ i, (canonicalPositiveDysonSolution S q hS hq (Real.exp_pos t)).u i) * Real.exp t
  have hF (t : ℝ) : HasDerivAt F (r t) t :=
    (fockRegularizedLogPotential_hasDerivAt_dyson S hS a z (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  have hD (t : ℝ) : HasDerivAt D (r t) t := by
    have h := (finiteDysonPotential_exp_hasDerivAt S q hS hq t).div_const (2 * N)
    convert h using 1
    dsimp only [r]
    field_simp
    <;> ring
  have hDiff (t : ℝ) : HasDerivAt (fun x => F x - D x) 0 t := by
    convert (hF t).sub (hD t) using 1 <;> simp
  have hconst (x y : ℝ) : F x - D x = F y - D y :=
    is_const_of_deriv_eq_zero (fun t => (hDiff t).differentiableAt) (fun t => (hDiff t).deriv) x y
  let H : ℕ → ℝ := fun n => Real.exp (n : ℝ)
  have hH : Tendsto H atTop atTop := Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hFnorm := fockRegularizedLogPotential_height_normalization S a z H (fun n => Real.exp_pos _) hH
  have hDraw := (finiteDysonPotential_height_normalization S q hS hq H (fun n => Real.exp_pos _) hH).div_const (2 * N)
  have hDnorm : Tendsto (fun n : ℕ => D (n : ℝ) - Real.log (H n)) atTop (nhds 0) := by
    convert hDraw using 1
    · funext n
      dsimp only [D, H]
      field_simp
      <;> ring
    · simp
  have hzero : Tendsto (fun n : ℕ => F (n : ℝ) - D (n : ℝ)) atTop (nhds 0) := by
    convert hFnorm.sub hDnorm using 1
    · funext n
      dsimp only [F, H]
      ring
    · simp
  have hc : Tendsto (fun n : ℕ => F (n : ℝ) - D (n : ℝ)) atTop
      (nhds (F (Real.log η) - D (Real.log η))) := by
    have he : (fun n : ℕ => F (n : ℝ) - D (n : ℝ)) = fun _ => F (Real.log η) - D (Real.log η) :=
      funext (fun n => hconst _ _)
    rw [he]
    exact tendsto_const_nhds
  have hz := tendsto_nhds_unique hc hzero
  have he := sub_eq_zero.mp hz
  simpa only [F, D, q, N, Real.exp_log hη] using he

end EllipticLaw.Section4
