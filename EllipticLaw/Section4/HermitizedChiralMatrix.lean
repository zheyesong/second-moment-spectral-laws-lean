module

public import EllipticLaw.Section4.HermitizedFockDyson

/-! # The grading matrix of the Hermitized profile -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitizedSign : HermitizedSite ι → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)

def hermitizedGrading : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  Matrix.diagonal hermitizedSign

theorem hermitizedSign_sq (u : HermitizedSite ι) : hermitizedSign u * hermitizedSign u = 1 := by
  cases u <;> simp [hermitizedSign]

theorem hermitizedGrading_mul_self : (hermitizedGrading (ι := ι)) * hermitizedGrading = 1 := by
  rw [hermitizedGrading, Matrix.diagonal_mul_diagonal]
  simpa only [hermitizedSign_sq] using (Matrix.diagonal_one : Matrix.diagonal (fun _ : HermitizedSite ι => (1 : ℂ)) = 1)

theorem hermitizedGrading_sandwich_apply (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ)
    (u v : HermitizedSite ι) :
    (hermitizedGrading * M * hermitizedGrading : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) u v = hermitizedSign u * M u v * hermitizedSign v := by
  simp [hermitizedGrading, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem hermitizedGrading_field (d : ι → ℂ) :
    hermitizedGrading * hermitizedDiagonalField d * hermitizedGrading = -hermitizedDiagonalField d := by
  ext u v
  rw [hermitizedGrading_sandwich_apply]
  cases u <;> cases v <;> simp [hermitizedSign, hermitizedDiagonalField, Matrix.fromBlocks, Matrix.conjTranspose_apply]

theorem hermitizedGrading_coefficient (S : Profile ι) (e : (ι × ι) × Bool) :
    hermitizedGrading * hermitizedCreationCoefficient S e * hermitizedGrading = -hermitizedCreationCoefficient S e := by
  ext u v
  rw [hermitizedGrading_sandwich_apply]
  rcases e with ⟨⟨i,j⟩,b⟩
  cases b <;> cases u <;> cases v <;>
    simp [hermitizedCreationCoefficient, hermitizedSign, Matrix.single_apply, ite_and] <;>
    split_ifs <;> simp_all

end EllipticLaw.Section4
