module

public import EllipticLaw.Section4.FockCreation

/-! # Word reversal and concrete right creation operators -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {α : Type*} [DecidableEq α]

theorem fockOperator_ext_single (S T : WordFockSpace α →L[ℂ] WordFockSpace α)
    (h : ∀ (w : List α) (c : ℂ), S (lp.single 2 w c) = T (lp.single 2 w c)) : S = T := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro w
  apply ContinuousLinearMap.ext
  intro c
  exact h w c

theorem fockOperator_ext_basis (S T : WordFockSpace α →L[ℂ] WordFockSpace α)
    (h : ∀ w : List α, S (fockBasis w) = T (fockBasis w)) : S = T := by
  apply fockOperator_ext_single
  intro w c
  have hc : lp.single (E := fun _ : List α => ℂ) 2 w c = c • fockBasis w := by
    rw [fockBasis, ← lp.single_smul]
    simp
  rw [hc, map_smul, map_smul, h w]

def fockReverseCoordinate (w : List α) : ℂ →ₗᵢ[ℂ] WordFockSpace α where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : List α => ℂ) 2 w.reverse
  norm_map' c := by
    change ‖lp.single (E := fun _ : List α => ℂ) 2 w.reverse c‖ = ‖c‖
    exact lp.norm_single (E := fun _ : List α => ℂ) (by norm_num) w.reverse c

theorem fockReverseCoordinate_orthogonal :
    OrthogonalFamily ℂ (fun _ : List α => ℂ) fockReverseCoordinate := by
  intro u v huv c d
  change inner ℂ (lp.single (E := fun _ : List α => ℂ) 2 u.reverse c)
    (lp.single (E := fun _ : List α => ℂ) 2 v.reverse d) = 0
  rw [lp.inner_single_left, lp.single_apply_ne]
  · simp
  · exact fun h => huv (List.reverse_injective h)

def fockReversalIsometry : WordFockSpace α →ₗᵢ[ℂ] WordFockSpace α :=
  fockReverseCoordinate_orthogonal.linearIsometry

def fockReversal : WordFockSpace α →L[ℂ] WordFockSpace α :=
  fockReversalIsometry.toContinuousLinearMap

theorem fockReversal_single (w : List α) (c : ℂ) :
    fockReversal (lp.single (E := fun _ : List α => ℂ) 2 w c) = lp.single 2 w.reverse c := by
  exact OrthogonalFamily.linearIsometry_apply_single fockReverseCoordinate_orthogonal c

theorem fockReversal_involutive : Function.Involutive (fockReversal (α := α)) := by
  have h : (fockReversal (α := α)).comp fockReversal = ContinuousLinearMap.id ℂ (WordFockSpace α) := by
    apply fockOperator_ext_single
    intro w c
    simp only [ContinuousLinearMap.comp_apply, fockReversal_single, List.reverse_reverse,
      ContinuousLinearMap.id_apply]
  intro ξ
  exact congrArg (fun T : WordFockSpace α →L[ℂ] WordFockSpace α => T ξ) h

theorem fockReversal_vacuum : fockReversal (fockVacuum (α := α)) = fockVacuum := by
  exact fockReversal_single [] 1

theorem fockReversal_adjoint : ContinuousLinearMap.adjoint (fockReversal (α := α)) = fockReversal := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro ψ
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := (fockReversalIsometry (α := α)).inner_map_map ψ (fockReversal ξ)
  change inner ℂ (fockReversal ψ) (fockReversal (fockReversal ξ)) = inner ℂ ψ (fockReversal ξ) at h
  rwa [fockReversal_involutive ξ] at h

def fockRightCreation (a : α) : WordFockSpace α →L[ℂ] WordFockSpace α :=
  fockReversal.comp ((fockCreation a).comp fockReversal)

theorem fockRightCreation_single (a : α) (w : List α) (c : ℂ) :
    fockRightCreation a (lp.single (E := fun _ : List α => ℂ) 2 w c) = lp.single 2 (w ++ [a]) c := by
  simp only [fockRightCreation, ContinuousLinearMap.comp_apply, fockReversal_single,
    fockCreation_single, List.reverse_cons, List.reverse_reverse]

theorem fockRightCreation_adjoint (a : α) :
    ContinuousLinearMap.adjoint (fockRightCreation a) =
      fockReversal.comp ((ContinuousLinearMap.adjoint (fockCreation a)).comp fockReversal) := by
  rw [fockRightCreation, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    fockReversal_adjoint]
  exact ContinuousLinearMap.comp_assoc _ _ _

end EllipticLaw.Section4
