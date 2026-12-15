module

public import EllipticLaw.Section4.SecondMoment
public import EllipticLaw.Appendix.DiagonalExpansion
public import EllipticLaw.Appendix.CoarsePermanentTheorem

/-! # The principal-subset form of the second moment in (4.1) -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem weightedActivePartition_one_eq_permanentOn (S : Profile ι) (I : Finset ι) :
    weightedActivePartition S (fun _ => 1) I = permanentOn S I := by
  rw [weightedActivePartition_as_induced]
  simp only [cycleMultiplier, Finset.prod_const_one, one_mul]
  rfl

theorem permanentOn_univ (S : Profile ι) : permanentOn S Finset.univ = Matrix.permanent S := by
  let e : ↥(Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  exact permanent_reindex_equiv S e

theorem activityMatrix_eq_addDiagonal (S : Profile ι) (q : ι → ℝ) :
    activityMatrix S q = addDiagonal S q := by
  ext i j
  by_cases hij : i = j <;> simp [activityMatrix, addDiagonal, Matrix.diagonal_apply, hij]

theorem permanent_activity_principal_expansion (S : Profile ι) (q : ι → ℝ) :
    Matrix.permanent (activityMatrix S q) =
      ∑ I : Finset ι, permanentOn S I * ∏ j ∈ Iᶜ, q j := by
  classical
  have hh := weightedActivePartition_addDiagonal S q (fun _ => 1) Finset.univ
  simp_rw [weightedActivePartition_one_eq_permanentOn] at hh
  rw [permanentOn_univ, ← activityMatrix_eq_addDiagonal] at hh
  simp only [Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff] at hh
  rw [hh]
  let e : Finset ι ≃ Finset ι := ⟨compl, compl, compl_compl, compl_compl⟩
  have he := e.sum_comp (fun I : Finset ι => permanentOn S I * ∏ j ∈ Iᶜ, q j)
  change (∑ I : Finset ι, permanentOn S Iᶜ * ∏ j ∈ (Iᶜ)ᶜ, q j) =
    ∑ I : Finset ι, permanentOn S I * ∏ j ∈ Iᶜ, q j at he
  simpa only [compl_compl, mul_comm] using he

theorem secondMoment_principal_expansion (L : CenteredUnitLaw) (w : PermutationPhases ι)
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ) :
    (∫ x, ‖randomPolynomialValue w S a z x‖ ^ 2 ∂sampleMeasure L ι) =
      ∑ I : Finset ι, permanentOn S I * ∏ j ∈ Iᶜ, diagonalActivity a z j := by
  rw [secondMoment_eq_permanent L w S hS, permanent_activity_principal_expansion]

end EllipticLaw.Section4
