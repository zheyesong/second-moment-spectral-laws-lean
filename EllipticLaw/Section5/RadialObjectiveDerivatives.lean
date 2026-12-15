module

public import EllipticLaw.Section5.RadialObjectiveConvexity
public import EllipticLaw.Section4.DysonRawTrial

/-! # The finite directional derivatives at the Dyson logarithmic coordinates -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem log_coordinate_exp_hasDerivAt (v h : ι → ℝ) (hv : ∀ i, 0 < v i) (i : ι) :
    HasDerivAt (fun t : ℝ => Real.exp (Real.log (v i) + t * h i)) (v i * h i) 0 := by
  have hh := (((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (Real.log (v i))).exp
  simpa only [id_eq, one_mul, zero_mul, add_zero, Real.exp_log (hv i)] using hh

theorem radialVariationalActivity_hasDerivAt_log_line (S : Profile ι) (η : ℝ)
    (v h : ι → ℝ) (hv : ∀ i, 0 < v i) (i : ι) :
    HasDerivAt (fun t : ℝ => radialVariationalActivity S η
      (fun j => Real.log (v j) + t * h j) i)
      (((∑ j, S i j * v j * h j) - dysonG S v η i * h i) / v i) 0 := by
  have hn := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (log_coordinate_exp_hasDerivAt v h hv j).const_mul (S i j))).const_add η
  have hh := hn.div (log_coordinate_exp_hasDerivAt v h hv i)
    (by simp only [zero_mul, add_zero, Real.exp_log (hv i)]; exact (hv i).ne')
  simp only [zero_mul, add_zero, Real.exp_log (hv _)] at hh
  convert hh using 1
  · rfl
  · unfold dysonG
    field_simp
    <;> ring

theorem radialVariationalKernel_first_hasDerivAt {a q : ℝ} (ha : 0 < a) (hqa : q < a) :
    HasDerivAt (fun x => radialVariationalKernel x q) (1 / a - q / a ^ 2) a := by
  have hh := ((Real.hasDerivAt_log ha.ne').sub_const 1).add
    ((hasDerivAt_const a q).div (hasDerivAt_id a) ha.ne')
  simp only [id_eq] at hh
  have hr : HasDerivAt (fun x : ℝ => Real.log x - 1 + q / x) (1 / a - q / a ^ 2) a := by
    convert hh using 1 <;> (first | rfl | ring)
  apply hr.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hqa] with x hx
  exact if_neg (not_le.mpr hx)

theorem radialVariationalKernel_at_dyson_hasDerivAt {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) (i : ι) :
    HasDerivAt (fun x => radialVariationalKernel x q) (D.u i * D.v i) (D.denominator i) := by
  have hd := D.denominator_pos hS (fun _ => hq) hη i
  have hg := dysonG_pos hS D.v_pos hη i
  have hl := dysonL_pos hS D.u_pos hη i
  have hlt : q < D.denominator i := lt_add_of_pos_right q (mul_pos hg hl)
  have he : 1 / D.denominator i - q / D.denominator i ^ 2 = D.u i * D.v i := by
    rw [D.u_eq i, D.v_eq i]
    change 1 / D.denominator i - q / D.denominator i ^ 2 =
      (dysonL S D.u η i / D.denominator i) * (dysonG S D.v η i / D.denominator i)
    field_simp [hd.ne']
    unfold PositiveDysonSolution.denominator
    ring
  rw [← he]
  exact radialVariationalKernel_first_hasDerivAt hd hlt

end EllipticLaw.Section5
