module

public import EllipticLaw.Section5.PlaneTreeOscillationBounds

/-! # Zero-field marked tree weights approach their diagonal-profile values -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_plane_weight_diagonal_error (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hSym : ∀ i j, K i j = K j i) (hRows : ∀ i, (∑ j, K i j) = 1)
    (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B)
    (t : MarkedPlaneTree) :
    ‖markedPlaneWeight t (weightedKernelProfile K b) (fun _ => 0) -
      markedPlaneWeight t (Matrix.diagonal (fun i => b i ^ 2)) (fun _ => 0)‖ ≤
      planeTreeOscillationConstant B t * averageKernelOscillation K b := by
  apply (norm_markedPlaneWeight_difference t _ _ _).trans
  by_cases hMark : planeTreeFirstTotal t + planeTreeSecondTotal t = 0
  · rw [markedPlaneMessage_zero_marks_field_independent _ t hMark (fun _ => 0) (fun _ => 1),
      markedPlaneMessage_zero_marks_field_independent _ t hMark (fun _ => 0) (fun _ => 1)]
    exact weighted_plane_message_diagonal_error K hK hSym hRows b hB hb hbB t
  · have hPos : 0 < planeTreeFirstTotal t + planeTreeSecondTotal t := Nat.pos_of_ne_zero hMark
    rw [markedPlaneMessage_zero_field_positive_marks _ t hPos,
      markedPlaneMessage_zero_field_positive_marks _ t hPos]
    simp only [averageMessageDifference, sub_self, norm_zero, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (planeTreeOscillationConstant_nonneg hB t) (averageKernelOscillation_nonneg K hK b)

theorem weighted_plane_weight_diagonal_unit_value (b : ι → ℝ) (t : MarkedPlaneTree) :
    markedPlaneWeight t (Matrix.diagonal (fun i => b i ^ 2)) (fun _ => 1) =
      ((∑ i, b i ^ (2 * planeTreeEdgeCount t)) / (Fintype.card ι : ℝ) : ℝ) := by
  simp only [markedPlaneWeight, markedPlaneMessage_diagonal_unit_field,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]

end EllipticLaw.Section5
