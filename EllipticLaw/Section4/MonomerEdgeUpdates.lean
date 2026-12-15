module

public import EllipticLaw.Section4.MonomerActivityUpdates
public import EllipticLaw.Section4.BinaryCapacityContraction

/-! # Edge insertion and the entropy contraction of a matching partition -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [LinearOrder ι]

def addMatchingEdge (S : Profile ι) (i j : ι) (w : ℝ) : Profile ι :=
  fun u v => S u v + if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then w else 0

theorem addMatchingEdge_symmetric (S : Profile ι) (hsym : ∀ u v, S u v = S v u)
    (i j : ι) (w : ℝ) : ∀ u v, addMatchingEdge S i j w u v = addMatchingEdge S i j w v u := by
  intro u v
  simp only [addMatchingEdge, hsym u v]
  congr 1
  simp only [and_comm, or_comm]

theorem monomerMatchingPartition_edge_outside (S : Profile ι) (m : ι → ℝ)
    (J : Finset ι) (i j : ι) (hi : i ∉ J) (w : ℝ) :
    monomerMatchingPartition (addMatchingEdge S i j w) m J = monomerMatchingPartition S m J := by
  apply monomerMatchingPartition_profile_congr
  intro u hu v hv _
  have hui : u ≠ i := fun h => hi (h ▸ hu)
  have hvi : v ≠ i := fun h => hi (h ▸ hv)
  simp [addMatchingEdge, hui, hvi]

theorem monomerMatchingPartition_edge_shift (S : Profile ι) (hsym : ∀ u v, S u v = S v u)
    (m : ι → ℝ) (J : Finset ι) (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) (w : ℝ) :
    monomerMatchingPartition (addMatchingEdge S i j w) m J = monomerMatchingPartition S m J +
      w * monomerMatchingPartition S m ((J.erase i).erase j) := by
  have hj' : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [monomerMatchingPartition_delete _ (addMatchingEdge_symmetric S hsym i j w) m J i hi,
    monomerMatchingPartition_edge_outside S m (J.erase i) i j (by simp) w]
  have hTerm (k : ι) (hk : k ∈ J.erase i) :
      addMatchingEdge S i j w i k * monomerMatchingPartition (addMatchingEdge S i j w) m ((J.erase i).erase k) =
        S i k * monomerMatchingPartition S m ((J.erase i).erase k) +
          if k = j then w * monomerMatchingPartition S m ((J.erase i).erase j) else 0 := by
    rw [monomerMatchingPartition_edge_outside S m ((J.erase i).erase k) i j (by simp) w]
    by_cases hkj : k = j
    · subst k
      simp [addMatchingEdge, hij, mul_add, add_mul]
    · simp [addMatchingEdge, hij, hkj]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', hj', if_true]
  rw [monomerMatchingPartition_delete S hsym m J i hi]
  ring

/-- One pairing step, proved from the finite bipartite correlation inequality and
scalar binary contraction. The monomers exclude the edge being inserted. -/
theorem bipartite_monomer_entropy_contraction (S : Profile ι)
    (hsym : ∀ u v, S u v = S v u) (hS : ∀ u v, 0 ≤ S u v)
    (color : ι → Bool) (hBi : ∀ u v, color u = color v → S u v = 0)
    (m : ι → ℝ) (hm : ∀ u, 0 ≤ m u) (J : Finset ι) (i j : ι)
    (hi : i ∈ J) (hj : j ∈ J) (hColor : color i ≠ color j)
    {w q L : ℝ} (hw : 0 ≤ w) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hLower : ∀ y : ℝ, 0 < y → ∀ z : ℝ, 0 < z →
      Real.exp (L + q * (Real.log y + Real.log z)) ≤
        monomerMatchingPartition S (addMonomerActivity (addMonomerActivity m i (w * y)) j z) J) :
    Real.exp (L - binaryEntropy q) ≤ monomerMatchingPartition (addMatchingEdge S i j w) m J := by
  have hij : i ≠ j := fun h => hColor (congrArg color h)
  rw [monomerMatchingPartition_edge_shift S hsym m J i j hi hj hij]
  have hZ (K : Finset ι) := monomerMatchingPartition_nonneg S m hS hm K
  have hh := binary_capacity_contraction
    (mul_nonneg hw (hZ ((J.erase i).erase j))) (mul_nonneg hw (hZ (J.erase i)))
    (hZ (J.erase j)) (hZ J)
    (bipartite_monomer_slice_determinant_nonneg S hsym hS color hBi m J i j hi hj hColor hw)
    hq0 hq1 (by
      intro y hy z hz
      simpa only [monomerMatchingPartition_bivariate_slice S hsym m J i j hi hj hij] using hLower y hy z hz)
  simpa only [add_comm] using hh

end EllipticLaw.Section4
