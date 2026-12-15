module

public import EllipticLaw.Section5.CyclicBandLocality
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Connected graph labels in a narrow cycle band stay close to the root -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem cyclicStepDistance_sub_triangle {n : ℕ} (i j k : Fin (n + 1)) :
    cyclicStepDistance n (k - i) ≤ cyclicStepDistance n (j - i) + cyclicStepDistance n (k - j) := by
  simp only [cyclicStepDistance, neg_sub]
  have h1 := Fin.intCast_val_sub_eq_sub_add_ite k i
  have h2 := Fin.intCast_val_sub_eq_sub_add_ite i k
  have h3 := Fin.intCast_val_sub_eq_sub_add_ite j i
  have h4 := Fin.intCast_val_sub_eq_sub_add_ite i j
  have h5 := Fin.intCast_val_sub_eq_sub_add_ite k j
  have h6 := Fin.intCast_val_sub_eq_sub_add_ite j k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  simp only [Fin.le_def] at h1 h2 h3 h4 h5 h6
  split_ifs at h1 h2 h3 h4 h5 h6 <;> omega

theorem cyclic_labels_walk_distance {V : Type*} {G : SimpleGraph V} {n W : ℕ}
    (φ : V → Fin (n + 1))
    (hEdge : ∀ v w, G.Adj v w → cyclicStepDistance n (φ w - φ v) ≤ W)
    {v w : V} (p : G.Walk v w) : cyclicStepDistance n (φ w - φ v) ≤ p.length * W := by
  induction p with
  | nil => simp [cyclicStepDistance]
  | @cons v u w hvu p ih =>
    have hTri := cyclicStepDistance_sub_triangle (φ v) (φ u) (φ w)
    have hStep := hEdge v u hvu
    simp only [SimpleGraph.Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem cyclic_connected_labels_distance {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {n W : ℕ} (φ : V → Fin (n + 1))
    (hEdge : ∀ v w, G.Adj v w → cyclicStepDistance n (φ w - φ v) ≤ W) (r v : V) :
    cyclicStepDistance n (φ v - φ r) ≤ Fintype.card V * W := by
  obtain ⟨p, hp⟩ := hG.exists_isPath r v
  exact (cyclic_labels_walk_distance φ hEdge p).trans (Nat.mul_le_mul_right W hp.length_lt.le)

end EllipticLaw.Section5
