module

public import EllipticLaw.Abstract.GeneratorPolynomialAlgebra
public import EllipticLaw.Abstract.JointLawAmplification

/-! # Joint star laws transfer freeness of all generator polynomials -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def blockJointPolynomial {κ : Type*} (b : PolynomialBlock κ) : WordPolynomial (κ × Bool) :=
  b.2.map (fun p => (p.1, p.2.map (fun s => (b.1, s))))

def blocksJointPolynomial {κ : Type*} : List (PolynomialBlock κ) → WordPolynomial (κ × Bool)
  | [] => [(1, [])]
  | b :: L => wordPolynomialMul (blockJointPolynomial b) (blocksJointPolynomial L)

variable {κ A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem blockJointPolynomial_eval (c : κ → A) (b : PolynomialBlock κ) :
    wordPolynomialEval (jointStarLetter c) (blockJointPolynomial b) = blockEval c b := by
  simp only [wordPolynomialEval, blockJointPolynomial, List.map_map, Function.comp_def,
    wordEval, blockEval]
  rfl

theorem blocksJointPolynomial_eval (c : κ → A) (L : List (PolynomialBlock κ)) :
    wordPolynomialEval (jointStarLetter c) (blocksJointPolynomial L) = blockProduct c L := by
  induction L with
  | nil => simp [blocksJointPolynomial, wordPolynomialEval, wordEval, blockProduct_nil]
  | cons b L ih =>
    rw [blocksJointPolynomial, wordPolynomialEval_mul, blockJointPolynomial_eval, ih,
      blockProduct_cons]

theorem blockProducts_expectation_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (c : κ → A) (d : κ → B) (hLaw : SameJointStarMoments φ ψ c d)
    (L : List (PolynomialBlock κ)) : φ (blockProduct c L) = ψ (blockProduct d L) := by
  have h := wordPolynomial_expectation_eq φ.toLinearMap ψ.toLinearMap (jointStarLetter c)
    (jointStarLetter d) hLaw (blocksJointPolynomial L)
  simpa only [blocksJointPolynomial_eval, ContinuousLinearMap.coe_coe] using h

theorem block_expectation_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (c : κ → A) (d : κ → B) (hLaw : SameJointStarMoments φ ψ c d)
    (b : PolynomialBlock κ) : φ (blockEval c b) = ψ (blockEval d b) := by
  have h := blockProducts_expectation_eq φ ψ c d hLaw [b]
  simpa only [blockProduct_cons, blockProduct_nil, mul_one] using h

theorem sameJointStarMoments_polynomial_freeness
    (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ) (c : κ → A) (d : κ → B)
    (hLaw : SameJointStarMoments φ ψ c d) (T : κ → Subalgebra ℂ B)
    (hFree : FreelyIndependentSubalgebras ψ.toLinearMap T)
    (hd : ∀ k, d k ∈ T k) (hdstar : ∀ k, star (d k) ∈ T k) :
    FreelyIndependentSubalgebras φ.toLinearMap (fun i => generatorPolynomialAlgebra (c i)) := by
  intro n i x hAlt hMem hZero
  have hLift (k : Fin (n + 1)) :
      ∃ P : WordPolynomial Bool, wordPolynomialEval (starLetter (c (i k))) P = x k := hMem k
  choose P hP using hLift
  let b : Fin (n + 1) → PolynomialBlock κ := fun k => (i k, P k)
  have hEval (k : Fin (n + 1)) : blockEval c (b k) = x k := hP k
  have hMemB (k : Fin (n + 1)) : blockEval d (b k) ∈ T (i k) :=
    blockEval_mem_subalgebra T d hd hdstar (b k)
  have hZeroB (k : Fin (n + 1)) : ψ (blockEval d (b k)) = 0 := by
    rw [← block_expectation_eq φ ψ c d hLaw (b k), hEval]
    exact hZero k
  have hB := hFree n i (fun k => blockEval d (b k)) hAlt hMemB hZeroB
  have hEq := blockProducts_expectation_eq φ ψ c d hLaw (List.ofFn b)
  have hA : blockProduct c (List.ofFn b) = (List.ofFn x).prod := by
    simp only [blockProduct, ← List.ofFn_comp']
    congr 2
    funext k
    exact hEval k
  have hBProd : blockProduct d (List.ofFn b) = (List.ofFn (fun k => blockEval d (b k))).prod := by
    simp only [blockProduct, List.ofFn_comp']
  change φ (List.ofFn x).prod = 0
  rw [← hA, hEq, hBProd]
  exact hB

end EllipticLaw.Abstract
