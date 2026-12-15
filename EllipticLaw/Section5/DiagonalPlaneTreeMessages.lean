module

public import EllipticLaw.Section5.WeightedKernelProfiles
public import EllipticLaw.Section5.ProfileWordTreeMoments

/-! # Exact rooted tree messages for diagonal variance profiles -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def planeTreeEdgeCount : MarkedPlaneTree → ℕ
  | .vertex _ _ => 0
  | .attach branch trunk => planeTreeEdgeCount branch + planeTreeEdgeCount trunk + 1

def planeTreeFirstTotal : MarkedPlaneTree → ℕ
  | .vertex k _ => k
  | .attach branch trunk => planeTreeFirstTotal branch + planeTreeFirstTotal trunk

def planeTreeSecondTotal : MarkedPlaneTree → ℕ
  | .vertex _ ℓ => ℓ
  | .attach branch trunk => planeTreeSecondTotal branch + planeTreeSecondTotal trunk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem treeMessageStep_diagonal (d : ι → ℝ) (f g : ι → ℂ) (i : ι) :
    treeMessageStep (Matrix.diagonal d) f g i = (d i : ℂ) * f i * g i := by
  simp only [treeMessageStep, treeWeightedMessage, Matrix.diagonal_apply,
    apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem markedPlaneMessage_diagonal (d : ι → ℝ) (a : ι → ℂ) (t : MarkedPlaneTree) (i : ι) :
    markedPlaneMessage t (Matrix.diagonal d) a i =
      (d i : ℂ) ^ planeTreeEdgeCount t * a i ^ planeTreeFirstTotal t *
        star (a i) ^ planeTreeSecondTotal t := by
  induction t with
  | vertex k ℓ => simp [markedPlaneMessage, planeTreeEdgeCount, planeTreeFirstTotal, planeTreeSecondTotal]
  | attach branch trunk hb ht =>
    change treeMessageStep (Matrix.diagonal d)
      (markedPlaneMessage branch (Matrix.diagonal d) a)
      (markedPlaneMessage trunk (Matrix.diagonal d) a) i = _
    rw [treeMessageStep_diagonal, hb, ht]
    simp only [planeTreeEdgeCount, planeTreeFirstTotal, planeTreeSecondTotal, pow_add, pow_one]
    ring

theorem markedPlaneMessage_diagonal_unit_field (b : ι → ℝ) (t : MarkedPlaneTree) (i : ι) :
    markedPlaneMessage t (Matrix.diagonal (fun i => b i ^ 2)) (fun _ => 1) i =
      (b i : ℂ) ^ (2 * planeTreeEdgeCount t) := by
  rw [markedPlaneMessage_diagonal]
  simp only [one_pow, star_one, mul_one, Complex.ofReal_pow, pow_mul]

theorem markedPlaneMessage_unit_field_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {B : ℝ} (hB : 0 ≤ B) (hRows : ∀ i, (∑ j, S i j) ≤ B ^ 2)
    (t : MarkedPlaneTree) (i : ι) :
    ‖markedPlaneMessage t S (fun _ => 1) i‖ ≤ B ^ (2 * planeTreeEdgeCount t) := by
  induction t generalizing i with
  | vertex k ℓ => simp [markedPlaneMessage, planeTreeEdgeCount]
  | attach branch trunk hb ht =>
    have h := treeMessageStep_norm_bound S hS (pow_nonneg hB _) (pow_nonneg hB _)
      hRows _ _ hb ht i
    change ‖treeMessageStep S _ _ i‖ ≤ _
    convert h using 1
    simp only [planeTreeEdgeCount, pow_add, mul_add, mul_one]
    ring

theorem markedPlaneMessage_zero_field_positive_marks (S : Profile ι) (t : MarkedPlaneTree)
    (hMark : 0 < planeTreeFirstTotal t + planeTreeSecondTotal t) :
    markedPlaneMessage t S (fun _ => 0) = 0 := by
  induction t with
  | vertex k ℓ =>
    funext i
    change (0 : ℂ) ^ k * star (0 : ℂ) ^ ℓ = 0
    change 0 < k + ℓ at hMark
    by_cases hk : k = 0
    · have hℓ : ℓ ≠ 0 := by omega
      simp [hℓ]
    · simp [hk]
  | attach branch trunk hb ht =>
    change treeMessageStep S (markedPlaneMessage branch S (fun _ => 0))
      (markedPlaneMessage trunk S (fun _ => 0)) = 0
    change 0 < (planeTreeFirstTotal branch + planeTreeFirstTotal trunk) +
      (planeTreeSecondTotal branch + planeTreeSecondTotal trunk) at hMark
    by_cases hBranch : 0 < planeTreeFirstTotal branch + planeTreeSecondTotal branch
    · rw [hb hBranch]
      funext i
      simp [treeMessageStep, treeWeightedMessage]
    · have hTrunk : 0 < planeTreeFirstTotal trunk + planeTreeSecondTotal trunk := by omega
      rw [ht hTrunk]
      funext i
      simp [treeMessageStep]

theorem markedPlaneMessage_zero_marks_field_independent (S : Profile ι) (t : MarkedPlaneTree)
    (hMark : planeTreeFirstTotal t + planeTreeSecondTotal t = 0) (a c : ι → ℂ) :
    markedPlaneMessage t S a = markedPlaneMessage t S c := by
  induction t with
  | vertex k ℓ =>
    change k + ℓ = 0 at hMark
    have hk : k = 0 := by omega
    have hℓ : ℓ = 0 := by omega
    simp [markedPlaneMessage, hk, hℓ]
  | attach branch trunk hb ht =>
    change (planeTreeFirstTotal branch + planeTreeFirstTotal trunk) +
      (planeTreeSecondTotal branch + planeTreeSecondTotal trunk) = 0 at hMark
    have hB : planeTreeFirstTotal branch + planeTreeSecondTotal branch = 0 := by omega
    have hT : planeTreeFirstTotal trunk + planeTreeSecondTotal trunk = 0 := by omega
    change treeMessageStep S _ _ = treeMessageStep S _ _
    rw [hb hB, ht hT]

end EllipticLaw.Section5
