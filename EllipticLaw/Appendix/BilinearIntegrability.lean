module

public import EllipticLaw.Appendix.StarSupportLaw

/-! # Appendix A.4: bilinear forms of independent square-integrable coordinate vectors -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateBilinearForm_comp_memLp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d e : ℕ} {X : Ω → Coordinates d} {Y : Ξ → Coordinates e}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 ν) (K : Fin d → Fin e → ℂ) :
    MemLp (fun ω : Ω × Ξ => coordinateBilinearForm K (X ω.1) (Y ω.2)) 2 (μ.prod ν) := by
  unfold coordinateBilinearForm
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro k _
  have hi := (hX.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).ofReal (K := ℂ)
  have hk := (hY.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)).ofReal (K := ℂ)
  simpa only [mul_assoc] using! (memLp_two_independent_mul hi hk).const_mul (K i k)

variable {P : PairLaw} {D : DiagonalLaw} (C : StarSupportCoupling P D)

theorem StarSupportCoupling.pair_fst_preserving :
    MeasurePreserving Prod.fst C.pairCoupling P.law := ⟨measurable_fst, C.pair_fst⟩

theorem StarSupportCoupling.pair_snd_preserving :
    MeasurePreserving Prod.snd C.pairCoupling C.target.pairMeasure := ⟨measurable_snd, C.pair_snd⟩

theorem StarSupportCoupling.diagonal_fst_preserving :
    MeasurePreserving Prod.fst C.diagonalCoupling D.law := ⟨measurable_fst, C.diagonal_fst⟩

theorem StarSupportCoupling.diagonal_snd_preserving :
    MeasurePreserving Prod.snd C.diagonalCoupling C.target.diagonalMeasure := ⟨measurable_snd, C.diagonal_snd⟩

theorem StarSupportCoupling.pairFirst_memLp :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => ω.1) 2 C.pairCoupling :=
  P.memLp_coordinates.comp_measurePreserving C.pair_fst_preserving

theorem StarSupportCoupling.pairSecond_memLp :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => ω.2) 2 C.pairCoupling :=
  C.target.pairCoordinates_memLp.comp_measurePreserving C.pair_snd_preserving

theorem StarSupportCoupling.diagonalFirst_memLp :
    MemLp (fun ω : Coordinates D.dim × Coordinates D.dim => ω.1) 2 C.diagonalCoupling :=
  D.memLp_coordinates.comp_measurePreserving C.diagonal_fst_preserving

theorem StarSupportCoupling.diagonalSecond_memLp :
    MemLp (fun ω : Coordinates D.dim × Coordinates D.dim => ω.2) 2 C.diagonalCoupling :=
  C.target.diagonalCoordinates_memLp.comp_measurePreserving C.diagonal_snd_preserving

theorem StarSupportCoupling.pairCoordinateDifference_memLp :
    MemLp (fun ω : Coordinates P.dim × Coordinates P.dim => ω.1 - ω.2) 2 C.pairCoupling := by
  simpa only [Pi.sub_apply] using! C.pairFirst_memLp.sub C.pairSecond_memLp

theorem StarSupportCoupling.diagonalCoordinateDifference_memLp :
    MemLp (fun ω : Coordinates D.dim × Coordinates D.dim => ω.1 - ω.2) 2 C.diagonalCoupling := by
  simpa only [Pi.sub_apply] using! C.diagonalFirst_memLp.sub C.diagonalSecond_memLp

theorem StarSupportCoupling.crossDifference_memLp (a : CrossCoefficients P P) :
    MemLp (fun ω : (Coordinates P.dim × Coordinates P.dim) × (Coordinates P.dim × Coordinates P.dim) =>
      crossLocalFunction P P a (ω.1.1, ω.2.1) - crossLocalFunction P P a (ω.1.2, ω.2.2))
      2 (C.pairCoupling.prod C.pairCoupling) := by
  have h1 := coordinateBilinearForm_comp_memLp C.pairFirst_memLp C.pairFirst_memLp (fun i k => a (i, k))
  have h2 := coordinateBilinearForm_comp_memLp C.pairSecond_memLp C.pairSecond_memLp (fun i k => a (i, k))
  simpa only [Pi.sub_apply, crossLocalFunction] using! h1.sub h2

end EllipticLaw
