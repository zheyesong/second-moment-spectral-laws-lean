module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Concrete creation operators on the full word Fock space

The Hilbert space is l2(List alpha, C). Prefixing one letter gives a genuine
bounded isometry. This starts the operator construction; no Brown or free-law
identification is built into these definitions.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev WordFockSpace (α : Type*) := lp (fun _ : List α => ℂ) 2

variable {α : Type*} [DecidableEq α]

def fockBasis (w : List α) : WordFockSpace α := lp.single (E := fun _ : List α => ℂ) 2 w 1

def fockVacuum : WordFockSpace α := fockBasis []

instance wordFockSpaceNontrivial : Nontrivial (WordFockSpace α) := by
  refine ⟨⟨fockVacuum, 0, ?_⟩⟩
  intro h
  have hh := congrArg (fun ξ : WordFockSpace α => ξ []) h
  simpa [fockVacuum, fockBasis] using hh

def fockPrefixCoordinate (a : α) (w : List α) : ℂ →ₗᵢ[ℂ] WordFockSpace α where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : List α => ℂ) 2 (a :: w)
  norm_map' c := by
    change ‖lp.single (E := fun _ : List α => ℂ) 2 (a :: w) c‖ = ‖c‖
    exact lp.norm_single (E := fun _ : List α => ℂ) (by norm_num) (a :: w) c

theorem fockPrefixCoordinate_orthogonal (a : α) :
    OrthogonalFamily ℂ (fun _ : List α => ℂ) (fockPrefixCoordinate a) := by
  intro u v huv c d
  change inner ℂ (lp.single (E := fun _ : List α => ℂ) 2 (a :: u) c) (lp.single (E := fun _ : List α => ℂ) 2 (a :: v) d) = 0
  rw [lp.inner_single_left, lp.single_apply_ne]
  · simp
  · exact fun h => huv (List.cons.inj h).2

def fockCreationIsometry (a : α) : WordFockSpace α →ₗᵢ[ℂ] WordFockSpace α :=
  (fockPrefixCoordinate_orthogonal a).linearIsometry

def fockCreation (a : α) : WordFockSpace α →L[ℂ] WordFockSpace α :=
  (fockCreationIsometry a).toContinuousLinearMap

theorem fockCreation_single (a : α) (w : List α) (c : ℂ) :
    fockCreation a (lp.single (E := fun _ : List α => ℂ) 2 w c) = lp.single (E := fun _ : List α => ℂ) 2 (a :: w) c := by
  change (fockPrefixCoordinate_orthogonal a).linearIsometry (lp.single (E := fun _ : List α => ℂ) 2 w c) = fockPrefixCoordinate a w c
  exact OrthogonalFamily.linearIsometry_apply_single (fockPrefixCoordinate_orthogonal a) c

theorem fockCreation_basis (a : α) (w : List α) :
    fockCreation a (fockBasis w) = fockBasis (a :: w) := fockCreation_single a w 1

theorem fockCreation_norm (a : α) : ‖fockCreation a‖ = 1 :=
  (fockCreationIsometry a).norm_toContinuousLinearMap

theorem fockBasis_norm (w : List α) : ‖fockBasis w‖ = 1 := by
  simpa only [fockBasis, norm_one] using lp.norm_single (E := fun _ : List α => ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) w (1 : ℂ)

theorem fockVacuum_norm : ‖fockVacuum (α := α)‖ = 1 := fockBasis_norm []

theorem inner_fockBasis (w : List α) (ξ : WordFockSpace α) :
    inner ℂ (fockBasis w) ξ = ξ w := by
  rw [fockBasis, lp.inner_single_left]
  simp

theorem fockAnnihilation_coordinate (a : α) (ξ : WordFockSpace α) (w : List α) :
    ContinuousLinearMap.adjoint (fockCreation a) ξ w = ξ (a :: w) := by
  rw [← inner_fockBasis w, ContinuousLinearMap.adjoint_inner_right, fockCreation_basis,
    inner_fockBasis]

theorem fockAnnihilation_vacuum (a : α) :
    ContinuousLinearMap.adjoint (fockCreation a) fockVacuum = 0 := by
  ext w
  rw [fockAnnihilation_coordinate]
  simp [fockVacuum, fockBasis, lp.single_apply_ne]

theorem fockAnnihilation_single (a b : α) (w : List α) (c : ℂ) :
    ContinuousLinearMap.adjoint (fockCreation a) (lp.single (E := fun _ : List α => ℂ) 2 (b :: w) c) =
      if a = b then lp.single (E := fun _ : List α => ℂ) 2 w c else 0 := by
  ext v
  rw [fockAnnihilation_coordinate]
  by_cases hab : a = b
  · subst b
    simp [lp.single_apply, Pi.single_apply]
  · simp [lp.single_apply, Pi.single_apply, hab]

theorem fockAnnihilation_creation (a b : α) :
    (ContinuousLinearMap.adjoint (fockCreation a)).comp (fockCreation b) =
      if a = b then ContinuousLinearMap.id ℂ (WordFockSpace α) else 0 := by
  apply ContinuousLinearMap.ext
  intro ξ
  ext w
  rw [ContinuousLinearMap.comp_apply, fockAnnihilation_coordinate]
  have hInner : inner ℂ (fockBasis (a :: w)) (fockCreation b ξ) =
      inner ℂ (ContinuousLinearMap.adjoint (fockCreation b) (fockBasis (a :: w))) ξ :=
    (ContinuousLinearMap.adjoint_inner_left (fockCreation b) ξ (fockBasis (a :: w))).symm
  rw [← inner_fockBasis (a :: w), hInner]
  unfold fockBasis
  rw [fockAnnihilation_single]
  by_cases hab : a = b
  · subst b
    simp only [if_pos rfl, ContinuousLinearMap.id_apply]
    exact inner_fockBasis w ξ
  · simp [Ne.symm hab, hab]

end EllipticLaw.Section4
