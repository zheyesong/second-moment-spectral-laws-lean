module

public import EllipticLaw.Section5.WeightedPowerMessageError
public import EllipticLaw.Section5.DiagonalPlaneTreeMessages

/-! # Mean oscillation controls every finite rooted tree coefficient -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem averageMessageDifference_triangle (f g h : ι → ℂ) :
    averageMessageDifference f h ≤ averageMessageDifference f g + averageMessageDifference g h := by
  have hPoint (i : ι) : ‖f i - h i‖ ≤ ‖f i - g i‖ + ‖g i - h i‖ := by
    have hEq : f i - h i = (f i - g i) + (g i - h i) := by ring
    rw [hEq]
    exact norm_add_le _ _
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hPoint i)
  rw [Finset.sum_add_distrib] at hSum
  exact (div_le_div_of_nonneg_right hSum (Nat.cast_nonneg _)).trans_eq (by
    unfold averageMessageDifference; ring)

theorem weighted_root_power_step_average_error (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hRows : ∀ i, (∑ j, K i j) = 1) (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B) (p q : ℕ) :
    averageMessageDifference
      (treeMessageStep (weightedKernelProfile K b) (fun j => (b j : ℂ) ^ (2 * p))
        (fun i => (b i : ℂ) ^ (2 * q))) (fun i => (b i : ℂ) ^ (2 * (p + q + 1))) ≤
      (B ^ (2 * q + 1) * ((2 * p + 1 : ℕ) : ℝ) * B ^ (2 * p)) * averageKernelOscillation K b := by
  have hE (i : ι) : treeMessageStep (weightedKernelProfile K b) (fun j => (b j : ℂ) ^ (2 * p))
      (fun i => (b i : ℂ) ^ (2 * q)) i - (b i : ℂ) ^ (2 * (p + q + 1)) =
      (((∑ j, weightedKernelProfile K b i j * b j ^ (2 * p)) * b i ^ (2 * q) -
        b i ^ (2 * (p + q + 1)) : ℝ) : ℂ) := by
    simp only [treeMessageStep, treeWeightedMessage]
    push_cast
    rfl
  simp only [averageMessageDifference, hE, Complex.norm_real, Real.norm_eq_abs]
  exact weighted_power_step_average_error K hK hRows b hB hb hbB p q

def planeTreeOscillationConstant (B : ℝ) : MarkedPlaneTree → ℝ
  | .vertex _ _ => 0
  | .attach branch trunk =>
      B ^ 2 * B ^ (2 * planeTreeEdgeCount trunk) * planeTreeOscillationConstant B branch +
      B ^ 2 * B ^ (2 * planeTreeEdgeCount branch) * planeTreeOscillationConstant B trunk +
      B ^ (2 * planeTreeEdgeCount trunk + 1) * ((2 * planeTreeEdgeCount branch + 1 : ℕ) : ℝ) *
        B ^ (2 * planeTreeEdgeCount branch)

theorem planeTreeOscillationConstant_nonneg {B : ℝ} (hB : 0 ≤ B) (t : MarkedPlaneTree) :
    0 ≤ planeTreeOscillationConstant B t := by
  induction t with
  | vertex k ℓ => exact le_refl _
  | attach branch trunk hb ht =>
    dsimp [planeTreeOscillationConstant]
    positivity

theorem weighted_plane_message_diagonal_error (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hSym : ∀ i j, K i j = K j i) (hRows : ∀ i, (∑ j, K i j) = 1)
    (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B)
    (t : MarkedPlaneTree) :
    averageMessageDifference (markedPlaneMessage t (weightedKernelProfile K b) (fun _ => 1))
      (markedPlaneMessage t (Matrix.diagonal (fun i => b i ^ 2)) (fun _ => 1)) ≤
        planeTreeOscillationConstant B t * averageKernelOscillation K b := by
  let S := weightedKernelProfile K b
  let D := Matrix.diagonal (fun i => b i ^ 2)
  have hS : ∀ i j, 0 ≤ S i j := weightedKernelProfile_nonneg K hK b hb
  have hSRows : ∀ i, (∑ j, S i j) ≤ B ^ 2 := weightedKernelProfile_row_bound K hK hRows b hB hb hbB
  have hSCols (j : ι) : (∑ i, S i j) ≤ B ^ 2 := by
    calc
      _ = ∑ i, S j i := Finset.sum_congr rfl (fun i _ => weightedKernelProfile_symmetric K hSym b i j)
      _ ≤ _ := hSRows j
  have hDNorm (t : MarkedPlaneTree) (i : ι) :
      ‖markedPlaneMessage t D (fun _ => 1) i‖ ≤ B ^ (2 * planeTreeEdgeCount t) := by
    rw [markedPlaneMessage_diagonal_unit_field]
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb i)]
    exact pow_le_pow_left₀ (hb i) (hbB i) _
  induction t with
  | vertex k ℓ => simp [markedPlaneMessage, averageMessageDifference, planeTreeOscillationConstant]
  | attach branch trunk hBranch hTrunk =>
    have hStep := treeMessageStep_average_difference S S hS
      (pow_nonneg hB (2 * planeTreeEdgeCount branch)) (pow_nonneg hB (2 * planeTreeEdgeCount trunk))
      hSRows hSCols
      (markedPlaneMessage branch S (fun _ => 1)) (markedPlaneMessage branch D (fun _ => 1))
      (markedPlaneMessage trunk S (fun _ => 1)) (markedPlaneMessage trunk D (fun _ => 1))
      (markedPlaneMessage_unit_field_bound S hS hB hSRows branch) (hDNorm branch)
      (markedPlaneMessage_unit_field_bound S hS hB hSRows trunk)
    have hSelf : averageProfileDifference S S = 0 := by simp [averageProfileDifference]
    rw [hSelf, mul_zero, zero_add] at hStep
    have hBD : markedPlaneMessage branch D (fun _ => 1) =
        fun i => (b i : ℂ) ^ (2 * planeTreeEdgeCount branch) := by
      funext i; exact markedPlaneMessage_diagonal_unit_field b branch i
    have hTD : markedPlaneMessage trunk D (fun _ => 1) =
        fun i => (b i : ℂ) ^ (2 * planeTreeEdgeCount trunk) := by
      funext i; exact markedPlaneMessage_diagonal_unit_field b trunk i
    have hAD : markedPlaneMessage (.attach branch trunk) D (fun _ => 1) =
        fun i => (b i : ℂ) ^ (2 * (planeTreeEdgeCount branch + planeTreeEdgeCount trunk + 1)) := by
      funext i; exact markedPlaneMessage_diagonal_unit_field b (.attach branch trunk) i
    have hModel := weighted_root_power_step_average_error K hK hRows b hB hb hbB
      (planeTreeEdgeCount branch) (planeTreeEdgeCount trunk)
    rw [← hBD, ← hTD, ← hAD] at hModel
    have hTri := averageMessageDifference_triangle
      (treeMessageStep S (markedPlaneMessage branch S (fun _ => 1)) (markedPlaneMessage trunk S (fun _ => 1)))
      (treeMessageStep S (markedPlaneMessage branch D (fun _ => 1)) (markedPlaneMessage trunk D (fun _ => 1)))
      (markedPlaneMessage (.attach branch trunk) D (fun _ => 1))
    have hBMul := mul_le_mul_of_nonneg_left hBranch
      (mul_nonneg (sq_nonneg B) (pow_nonneg hB (2 * planeTreeEdgeCount trunk)))
    have hTMul := mul_le_mul_of_nonneg_left hTrunk
      (mul_nonneg (sq_nonneg B) (pow_nonneg hB (2 * planeTreeEdgeCount branch)))
    change averageMessageDifference (treeMessageStep S _ _) _ ≤ _
    dsimp only [planeTreeOscillationConstant]
    nlinarith

end EllipticLaw.Section5
