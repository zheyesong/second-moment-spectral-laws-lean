module

public import EllipticLaw.Appendix.SupportLawEnvelope

/-! # Build the fixed-support input from the ambient pair and diagonal moments

Faithfulness of the support maps transfers L2 integrability and centering to the
real coordinates. Coordinate centering is therefore a consequence of the paper's
ambient centering hypotheses.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.memLp_coordinates_of_labels (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hU : MemLp P.U 2 μ) (hV : MemLp P.V 2 μ) :
    MemLp (fun x : Coordinates P.dim => x) 2 μ := by
  have hu := hU.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
  have hv := hV.continuousLinearMap_comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have hj : MemLp (fun x => (P.U x,P.V x)) 2 μ := by
    convert! hu.add hv using 1
    funext x
    simp
  have hh := hj.continuousLinearMap_comp P.coordinateReconstruction
  simpa only [P.coordinateReconstruction_apply] using! hh

theorem DiagonalLaw.memLp_coordinates_of_label (D : DiagonalLaw) (μ : Measure (Coordinates D.dim))
    (hD : MemLp D.label 2 μ) : MemLp (fun x : Coordinates D.dim => x) 2 μ := by
  have hh := hD.continuousLinearMap_comp D.coordinateReconstruction
  simpa only [D.coordinateReconstruction_apply] using! hh

theorem PairLaw.centered_coordinates_of_labels (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hU : Integrable P.U μ) (hV : Integrable P.V μ)
    (hmU : (∫ x, P.U x ∂μ)=0) (hmV : (∫ x, P.V x ∂μ)=0) :
    (∫ x : Coordinates P.dim, x ∂μ)=0 := by
  have hh := P.coordinateReconstruction.integral_comp_comm (hU.prodMk hV)
  simp only [P.coordinateReconstruction_apply] at hh
  rw [integral_pair hU hV,hmU,hmV] at hh
  exact hh.trans (map_zero _)

theorem DiagonalLaw.centered_coordinates_of_label (D : DiagonalLaw) (μ : Measure (Coordinates D.dim))
    (hD : Integrable D.label μ) (hmD : (∫ x, D.label x ∂μ)=0) :
    (∫ x : Coordinates D.dim, x ∂μ)=0 := by
  have hh := D.coordinateReconstruction.integral_comp_comm hD
  simp only [D.coordinateReconstruction_apply] at hh
  rw [hmD,map_zero] at hh
  exact hh

def StarSupportLaw.ofAmbientMoments (P : PairLaw) (D : DiagonalLaw)
    (μ : Measure (Coordinates P.dim)) (ν : Measure (Coordinates D.dim))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hU : MemLp P.U 2 μ) (hV : MemLp P.V 2 μ) (hD : MemLp D.label 2 ν)
    (hUV : MemLp (fun x => P.U x*P.V x) 2 μ)
    (hmU : (∫ x, P.U x ∂μ)=0) (hmV : (∫ x, P.V x ∂μ)=0)
    (hmD : (∫ x, D.label x ∂ν)=0) (hmUV : (∫ x, P.U x*P.V x ∂μ)=P.tau)
    (hvU : (∫ x, ‖P.U x‖^2 ∂μ)=1) (hvV : (∫ x, ‖P.V x‖^2 ∂μ)=1)
    (hvD : (∫ x, ‖D.label x‖^2 ∂ν)=1) : StarSupportLaw P D where
  pairMeasure := μ
  diagonalMeasure := ν
  pairProbability := inferInstance
  diagonalProbability := inferInstance
  pairCoordinates_memLp := P.memLp_coordinates_of_labels μ hU hV
  diagonalCoordinates_memLp := D.memLp_coordinates_of_label ν hD
  pairCoordinates_centered := P.centered_coordinates_of_labels μ
    (hU.integrable (by norm_num)) (hV.integrable (by norm_num)) hmU hmV
  diagonalCoordinates_centered := D.centered_coordinates_of_label ν (hD.integrable (by norm_num)) hmD
  centeredProduct_memLp := hUV.sub (memLp_const P.tau)
  centeredProduct_centered := by
    rw [integral_sub (hUV.integrable (by norm_num)) (integrable_const _),
      hmUV,integral_const,probReal_univ,one_smul,sub_self]
  variance_U := hvU
  variance_V := hvV
  diagonal_variance := hvD

end EllipticLaw
