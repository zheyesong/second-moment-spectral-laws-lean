module

public import EllipticLaw.Appendix.StarBlockMeasure

/-! # Appendix A.3: every restricted-star feature is a centered support tensor -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starFeatureSupport (f : StarFeatureIndex ι P.dim D.dim) : Finset (Option ι) :=
  match f with
  | .constant => ∅
  | .diagonal _ => {none}
  | .linear j _ => {some j}
  | .within j => {some j}
  | .cross e _ _ => {some e.1.1, some e.1.2}

def starFeatureFactor (f : StarFeatureIndex ι P.dim D.dim) :
    (b : Option ι) → starBlockCoordinates P D b → ℂ :=
  match f with
  | .constant => fun _ _ => 1
  | .diagonal i => fun b => match b with
      | none => fun x => (x i : ℂ)
      | some _ => fun _ => 1
  | .linear j i => fun b => match b with
      | none => fun _ => 1
      | some k => fun x => if k = j then (x i : ℂ) else 1
  | .within j => fun b => match b with
      | none => fun _ => 1
      | some k => fun x => if k = j then P.U x * P.V x - P.tau else 1
  | .cross e i k => fun b => match b with
      | none => fun _ => 1
      | some j => fun x => if j = e.1.1 then (x i : ℂ) else if j = e.1.2 then (x k : ℂ) else 1

theorem starFeatureFactor_memLp (f : StarFeatureIndex ι P.dim D.dim) (b : Option ι) :
    MemLp (starFeatureFactor P D f b) 2 (starBlockMeasure P D b) := by
  cases f with
  | constant => exact memLp_const 1
  | diagonal i =>
    cases b with
    | none => exact (D.memLp_realCoordinate i).ofReal
    | some j => exact memLp_const 1
  | linear j i =>
    cases b with
    | none => exact memLp_const 1
    | some k =>
      by_cases h : k = j
      · simpa only [starFeatureFactor, h, ite_true] using! (P.memLp_realCoordinate i).ofReal (K := ℂ)
      · simpa only [starFeatureFactor, h, ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 P.law)
  | within j =>
    cases b with
    | none => exact memLp_const 1
    | some k =>
      by_cases h : k = j
      · simpa only [starFeatureFactor, h, ite_true] using P.memLp_centeredProduct
      · simpa only [starFeatureFactor, h, ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 P.law)
  | cross e i k =>
    cases b with
    | none => exact memLp_const 1
    | some j =>
      by_cases h : j = e.1.1
      · simpa only [starFeatureFactor, h, ite_true] using! (P.memLp_realCoordinate i).ofReal (K := ℂ)
      · by_cases h' : j = e.1.2
        · simpa only [starFeatureFactor, h, h', ne_of_gt e.2, ite_true, ite_false] using! (P.memLp_realCoordinate k).ofReal (K := ℂ)
        · simpa only [starFeatureFactor, h, h', ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 P.law)

theorem starFeatureFactor_outside (f : StarFeatureIndex ι P.dim D.dim) (b : Option ι)
    (hb : b ∉ starFeatureSupport P D f) : starFeatureFactor P D f b = 1 := by
  cases f <;> cases b <;> funext x <;> simp_all [starFeatureFactor, starFeatureSupport]

theorem starFeatureFactor_centered (f : StarFeatureIndex ι P.dim D.dim) (b : Option ι)
    (hb : b ∈ starFeatureSupport P D f) :
    (∫ x, starFeatureFactor P D f b x ∂starBlockMeasure P D b) = 0 := by
  have hP (i : Fin P.dim) : (∫ x : Coordinates P.dim, (x i : ℂ) ∂P.law) = 0 := by
    rw [integral_complex_ofReal, P.centered_realCoordinate, Complex.ofReal_zero]
  have hD (i : Fin D.dim) : (∫ x : Coordinates D.dim, (x i : ℂ) ∂D.law) = 0 := by
    rw [integral_complex_ofReal, D.centered_realCoordinate, Complex.ofReal_zero]
  cases f with
  | constant => simp [starFeatureSupport] at hb
  | diagonal i =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor]
  | linear j i =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor]
  | within j =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor, P.centeredProduct_mean]
  | cross e i k =>
    cases b with
    | none => simp [starFeatureSupport] at hb
    | some j =>
      have hj : j = e.1.1 ∨ j = e.1.2 := by simpa [starFeatureSupport] using hb
      rcases hj with rfl | rfl
      · simp [starFeatureFactor, hP]
      · simp [starFeatureFactor, ne_of_gt e.2, hP]

theorem starFeatureFactor_prod (f : StarFeatureIndex ι P.dim D.dim)
    (x : (b : Option ι) → starBlockCoordinates P D b) :
    (∏ b, starFeatureFactor P D f b (x b)) =
      starFeatureValue P D f (starBlockSampleEquiv P D ι x) := by
  rw [Fintype.prod_option]
  cases f with
  | constant => simp [starFeatureFactor, starFeatureValue]
  | diagonal i => simp [starFeatureFactor, starFeatureValue, starBlockSampleEquiv_apply]
  | linear j i => simp [starFeatureFactor, starFeatureValue, starBlockSampleEquiv_apply]
  | within j => simp [starFeatureFactor, starFeatureValue, starBlockSampleEquiv_apply]
  | cross e i k =>
    simp only [starFeatureFactor, one_mul, starFeatureValue, starBlockSampleEquiv_apply]
    have hp := Finset.prod_eq_mul_of_mem e.1.1 e.1.2
      (Finset.mem_univ _) (Finset.mem_univ _) (ne_of_lt e.2)
      (f := fun j => if j = e.1.1 then (x (some j) i : ℂ)
        else if j = e.1.2 then (x (some j) k : ℂ) else 1)
      (fun j _ h => by simp [h.1, h.2])
    simpa only [ite_true, eq_self, ne_of_gt e.2, ite_false] using hp

end EllipticLaw
