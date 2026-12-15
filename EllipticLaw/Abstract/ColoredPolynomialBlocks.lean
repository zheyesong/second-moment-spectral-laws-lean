module

public import EllipticLaw.Abstract.Freeness
public import EllipticLaw.Abstract.RegularizedStarMoments
public import Mathlib.Data.List.Chain

/-! # Colored polynomial blocks and the finite centering expansion -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

abbrev PolynomialBlock (κ : Type*) := κ × WordPolynomial Bool

def centeredBlock {κ : Type*} (m : PolynomialBlock κ → ℂ) (b : PolynomialBlock κ) :
    PolynomialBlock κ := (b.1, b.2 ++ [(-m b, [])])

def blockCorrections {κ : Type*} (m : PolynomialBlock κ → ℂ) :
    List (PolynomialBlock κ) → List (ℂ × List (PolynomialBlock κ))
  | [] => []
  | b :: bs => (m b, bs) :: (blockCorrections m bs).map
      (fun t => (t.1, centeredBlock m b :: t.2))

variable {κ A : Type*} [Ring A] [Algebra ℂ A] [Star A]

def blockEval (c : κ → A) (b : PolynomialBlock κ) : A :=
  wordPolynomialEval (fun s => if s then star (c b.1) else c b.1) b.2

def blockProduct (c : κ → A) (L : List (PolynomialBlock κ)) : A := (L.map (blockEval c)).prod

theorem centeredBlock_eval (c : κ → A) (m : PolynomialBlock κ → ℂ) (b : PolynomialBlock κ) :
    blockEval c (centeredBlock m b) = blockEval c b - m b • (1 : A) := by
  simp [blockEval, centeredBlock, wordPolynomialEval_append, wordPolynomialEval, wordEval,
    sub_eq_add_neg]

theorem blockProduct_nil (c : κ → A) : blockProduct c [] = 1 := rfl

theorem blockProduct_cons (c : κ → A) (b : PolynomialBlock κ) (L : List (PolynomialBlock κ)) :
    blockProduct c (b :: L) = blockEval c b * blockProduct c L := rfl

theorem blockProduct_append (c : κ → A) (L K : List (PolynomialBlock κ)) :
    blockProduct c (L ++ K) = blockProduct c L * blockProduct c K := by
  simp [blockProduct, List.map_append, List.prod_append]

theorem blockCorrections_shorter (m : PolynomialBlock κ → ℂ) (L : List (PolynomialBlock κ)) :
    ∀ t ∈ blockCorrections m L, t.2.length < L.length := by
  induction L with
  | nil => simp [blockCorrections]
  | cons b L ih =>
    intro t ht
    simp only [blockCorrections, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · simp
    · simpa only [List.length_cons, Nat.add_lt_add_iff_right] using ih s hs

theorem blockCorrections_prefix_sum (c : κ → A) (b : PolynomialBlock κ)
    (T : List (ℂ × List (PolynomialBlock κ))) :
    (T.map (fun t => t.1 • (blockEval c b * blockProduct c t.2))).sum =
      blockEval c b * (T.map (fun t => t.1 • blockProduct c t.2)).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons, List.sum_cons, ih,
      mul_add, mul_smul_comm]

theorem blockProduct_centering_expansion (c : κ → A) (m : PolynomialBlock κ → ℂ)
    (L : List (PolynomialBlock κ)) :
    blockProduct c L = blockProduct c (L.map (centeredBlock m)) +
      ((blockCorrections m L).map (fun t => t.1 • blockProduct c t.2)).sum := by
  induction L with
  | nil => simp [blockProduct_nil, blockCorrections]
  | cons b L ih =>
    simp only [List.map_cons, blockProduct_cons, blockCorrections, List.sum_cons,
      List.map_map, Function.comp_def]
    rw [blockCorrections_prefix_sum, centeredBlock_eval, ih]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_add, smul_add]
    abel

theorem blocks_alternating_or_merge (L : List (PolynomialBlock κ)) :
    L.IsChain (fun a b => a.1 ≠ b.1) ∨
      ∃ P a b Q, L = P ++ a :: b :: Q ∧ a.1 = b.1 := by
  induction L with
  | nil => exact Or.inl .nil
  | cons a L ih =>
    cases L with
    | nil => exact Or.inl (.singleton a)
    | cons b Q =>
      by_cases hab : a.1 = b.1
      · exact Or.inr ⟨[], a, b, Q, rfl, hab⟩
      · rcases ih with h | ⟨P, x, y, T, h, hxy⟩
        · exact Or.inl (List.isChain_cons_cons.mpr ⟨hab, h⟩)
        · exact Or.inr ⟨a :: P, x, y, T, by simpa using congrArg (List.cons a) h, hxy⟩

theorem blockProduct_merge (c : κ → A) (P Q : List (PolynomialBlock κ))
    (a b : PolynomialBlock κ) (h : a.1 = b.1) :
    blockProduct c (P ++ a :: b :: Q) =
      blockProduct c (P ++ (a.1, wordPolynomialMul a.2 b.2) :: Q) := by
  simp only [blockProduct_append, blockProduct_cons, blockEval, wordPolynomialEval_mul, h]
  rw [mul_assoc]

theorem free_blockProduct_zero (φ : A →ₗ[ℂ] ℂ) (S : κ → Subalgebra ℂ A)
    (hFree : FreelyIndependentSubalgebras φ S) (c : κ → A)
    (L : List (PolynomialBlock κ)) (hne : L ≠ [])
    (hAlt : L.IsChain (fun a b => a.1 ≠ b.1))
    (hMem : ∀ b ∈ L, blockEval c b ∈ S b.1)
    (hZero : ∀ b ∈ L, φ (blockEval c b) = 0) : φ (blockProduct c L) = 0 := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons b L =>
   let n := L.length
   let get : Fin (n + 1) → PolynomialBlock κ := (b :: L).get
   have hList : List.ofFn get = b :: L := List.ofFn_get _
   have hAlt' : ∀ k : Fin n, (get k.castSucc).1 ≠ (get k.succ).1 := by
    intro k
    rw [List.isChain_iff_getElem] at hAlt
    exact hAlt k (by simpa only [List.length_cons] using Nat.succ_lt_succ k.isLt)
   have h := hFree n (fun k => (get k).1) (fun k => blockEval c (get k)) hAlt'
    (fun k => hMem _ (by rw [← hList]; exact List.mem_ofFn.mpr ⟨k, rfl⟩))
    (fun k => hZero _ (by rw [← hList]; exact List.mem_ofFn.mpr ⟨k, rfl⟩))
   simpa only [List.ofFn_comp', hList, blockProduct] using h

end EllipticLaw.Abstract
