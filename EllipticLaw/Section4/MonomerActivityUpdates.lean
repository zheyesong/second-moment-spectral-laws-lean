module

public import EllipticLaw.Section4.BipartiteMonomerCorrelation

/-! # Exact one- and two-monomer activity expansions -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [LinearOrder ι]

def addMonomerActivity (m : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  Function.update m i (m i + t)

theorem addMonomerActivity_apply (m : ι → ℝ) (i : ι) (t : ℝ) (k : ι) :
    addMonomerActivity m i t k = m k + if k = i then t else 0 := by
  by_cases hk : k = i
  · subst k
    simp [addMonomerActivity]
  · simp [addMonomerActivity, Function.update_of_ne hk, hk]

theorem monomerMatchingPartition_activity_outside (S : Profile ι) (m : ι → ℝ) (J : Finset ι)
    (i : ι) (hi : i ∉ J) (t : ℝ) :
    monomerMatchingPartition S (addMonomerActivity m i t) J = monomerMatchingPartition S m J := by
  apply monomerMatchingPartition_monomer_congr
  intro k hk
  have hki : k ≠ i := fun h => hi (h ▸ hk)
  simp only [addMonomerActivity_apply, if_neg hki, add_zero]

theorem monomerMatchingPartition_activity_shift (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i : ι) (hi : i ∈ J) (t : ℝ) :
    monomerMatchingPartition S (addMonomerActivity m i t) J =
      monomerMatchingPartition S m J + t * monomerMatchingPartition S m (J.erase i) := by
  rw [monomerMatchingPartition_delete S hsym (addMonomerActivity m i t) J i hi,
    addMonomerActivity_apply, if_pos rfl,
    monomerMatchingPartition_activity_outside S m (J.erase i) i (Finset.notMem_erase i J) t]
  have hSum : (∑ j ∈ J.erase i, S i j *
      monomerMatchingPartition S (addMonomerActivity m i t) ((J.erase i).erase j)) =
      ∑ j ∈ J.erase i, S i j * monomerMatchingPartition S m ((J.erase i).erase j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [monomerMatchingPartition_activity_outside S m ((J.erase i).erase j) i
      (by simp) t]
  rw [hSum, monomerMatchingPartition_delete S hsym m J i hi]
  ring

theorem monomerMatchingPartition_two_activity_shifts (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) (s t : ℝ) :
    monomerMatchingPartition S (addMonomerActivity (addMonomerActivity m i s) j t) J =
      monomerMatchingPartition S m J + s * monomerMatchingPartition S m (J.erase i) +
        t * monomerMatchingPartition S m (J.erase j) +
          s * t * monomerMatchingPartition S m ((J.erase i).erase j) := by
  have hi' : i ∈ J.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  rw [monomerMatchingPartition_activity_shift S hsym (addMonomerActivity m i s) J j hj,
    monomerMatchingPartition_activity_shift S hsym m J i hi,
    monomerMatchingPartition_activity_shift S hsym m (J.erase j) i hi',
    Finset.erase_right_comm (s := J) (a := j) (b := i)]
  ring

theorem monomerMatchingPartition_bivariate_slice (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (m : ι → ℝ) (J : Finset ι) (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (b y z : ℝ) :
    monomerMatchingPartition S (addMonomerActivity (addMonomerActivity m i (b * y)) j z) J =
      (b * monomerMatchingPartition S m ((J.erase i).erase j)) * y * z +
        (b * monomerMatchingPartition S m (J.erase i)) * y +
          monomerMatchingPartition S m (J.erase j) * z + monomerMatchingPartition S m J := by
  rw [monomerMatchingPartition_two_activity_shifts S hsym m J i j hi hj hij]
  ring

theorem bipartite_monomer_slice_determinant_nonneg (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (hS : ∀ i j, 0 ≤ S i j) (color : ι → Bool)
    (hBi : ∀ i j, color i = color j → S i j = 0) (m : ι → ℝ) (J : Finset ι)
    (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hColor : color i ≠ color j) {b : ℝ} (hb : 0 ≤ b) :
    (b * monomerMatchingPartition S m (J.erase i)) * monomerMatchingPartition S m (J.erase j) ≤
      (b * monomerMatchingPartition S m ((J.erase i).erase j)) * monomerMatchingPartition S m J := by
  have hh := mul_le_mul_of_nonneg_left (bipartite_monomer_cross_correlation S hsym hS color hBi m J i j hi hj hColor) hb
  nlinarith

end EllipticLaw.Section4
