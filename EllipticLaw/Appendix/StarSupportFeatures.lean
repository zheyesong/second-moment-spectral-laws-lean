module

public import EllipticLaw.Appendix.StarSupportLaw

/-! # Appendix A.4: the same centered features under another law on the supports -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)

abbrev StarSupportLaw.blockMeasure {ι : Type*} : (b : Option ι) → Measure (starBlockCoordinates P D b)
  | none => L.diagonalMeasure
  | some _ => L.pairMeasure

instance StarSupportLaw.block_probability {ι : Type*} (b : Option ι) :
    IsProbabilityMeasure (L.blockMeasure b) := by cases b <;> infer_instance

theorem StarSupportLaw.pairCoordinate_memLp (i : Fin P.dim) :
    MemLp (fun x : Coordinates P.dim => x i) 2 L.pairMeasure :=
  L.pairCoordinates_memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem StarSupportLaw.diagonalCoordinate_memLp (i : Fin D.dim) :
    MemLp (fun x : Coordinates D.dim => x i) 2 L.diagonalMeasure :=
  L.diagonalCoordinates_memLp.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem StarSupportLaw.pairCoordinate_centered (i : Fin P.dim) :
    (∫ x : Coordinates P.dim, x i ∂L.pairMeasure) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (L.pairCoordinates_memLp.integrable (by norm_num))
  rw [L.pairCoordinates_centered, map_zero] at h
  exact h

theorem StarSupportLaw.diagonalCoordinate_centered (i : Fin D.dim) :
    (∫ x : Coordinates D.dim, x i ∂L.diagonalMeasure) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (L.diagonalCoordinates_memLp.integrable (by norm_num))
  rw [L.diagonalCoordinates_centered, map_zero] at h
  exact h

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem StarSupportLaw.featureFactor_memLp (f : StarFeatureIndex ι P.dim D.dim) (b : Option ι) :
    MemLp (starFeatureFactor P D f b) 2 (L.blockMeasure b) := by
  cases f with
  | constant => exact memLp_const 1
  | diagonal i =>
    cases b with
    | none => exact (L.diagonalCoordinate_memLp i).ofReal
    | some j => exact memLp_const 1
  | linear j i =>
    cases b with
    | none => exact memLp_const 1
    | some k =>
      by_cases h : k = j
      · simpa only [starFeatureFactor, h, ite_true] using! (L.pairCoordinate_memLp i).ofReal (K := ℂ)
      · simpa only [starFeatureFactor, h, ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 L.pairMeasure)
  | within j =>
    cases b with
    | none => exact memLp_const 1
    | some k =>
      by_cases h : k = j
      · simpa only [starFeatureFactor, h, ite_true] using L.centeredProduct_memLp
      · simpa only [starFeatureFactor, h, ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 L.pairMeasure)
  | cross e i k =>
    cases b with
    | none => exact memLp_const 1
    | some j =>
      by_cases h : j = e.1.1
      · simpa only [starFeatureFactor, h, ite_true] using! (L.pairCoordinate_memLp i).ofReal (K := ℂ)
      · by_cases h' : j = e.1.2
        · simpa only [starFeatureFactor, h, h', ne_of_gt e.2, ite_true, ite_false] using! (L.pairCoordinate_memLp k).ofReal (K := ℂ)
        · simpa only [starFeatureFactor, h, h', ite_false] using (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 L.pairMeasure)


theorem StarSupportLaw.featureFactor_centered (f : StarFeatureIndex ι P.dim D.dim) (b : Option ι)
    (hb : b ∈ starFeatureSupport P D f) :
    (∫ x, starFeatureFactor P D f b x ∂L.blockMeasure b) = 0 := by
  have hP (i : Fin P.dim) : (∫ x : Coordinates P.dim, (x i : ℂ) ∂L.pairMeasure) = 0 := by
    rw [integral_complex_ofReal, L.pairCoordinate_centered, Complex.ofReal_zero]
  have hD (i : Fin D.dim) : (∫ x : Coordinates D.dim, (x i : ℂ) ∂L.diagonalMeasure) = 0 := by
    rw [integral_complex_ofReal, L.diagonalCoordinate_centered, Complex.ofReal_zero]
  cases f with
  | constant => simp [starFeatureSupport] at hb
  | diagonal i =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor]
  | linear j i =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor]
  | within j =>
    cases b <;> simp_all [starFeatureSupport, starFeatureFactor, L.centeredProduct_centered]
  | cross e i k =>
    cases b with
    | none => simp [starFeatureSupport] at hb
    | some j =>
      have hj : j = e.1.1 ∨ j = e.1.2 := by simpa [starFeatureSupport] using hb
      rcases hj with rfl | rfl
      · simp [starFeatureFactor, hP]
      · simp [starFeatureFactor, ne_of_gt e.2, hP]


end EllipticLaw
