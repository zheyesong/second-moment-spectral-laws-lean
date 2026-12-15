module

public import EllipticLaw.Section4.FockWordOperators
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.Algebra.Module.Star

/-! # The explicit antiunitary that reverses and flips Fock words -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {κ : Type*} [DecidableEq κ]

def fockTomitaWord (w : List (κ × Bool)) : List (κ × Bool) := w.reverse.map flipFockLetter

theorem fockTomitaWord_involutive : Function.Involutive (fockTomitaWord (κ := κ)) := by
  intro w
  simp [fockTomitaWord, List.map_reverse, List.map_map, Function.comp_def, flipFockLetter_involutive]

def fockTomitaCoordinate (w : List (κ × Bool)) : ℂ →ₗᵢ[ℂ] CircularFockSpace κ where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : List (κ × Bool) => ℂ) 2 (fockTomitaWord w)
  norm_map' c := lp.norm_single (E := fun _ : List (κ × Bool) => ℂ) (by norm_num) _ c

theorem fockTomitaCoordinate_orthogonal :
    OrthogonalFamily ℂ (fun _ : List (κ × Bool) => ℂ) fockTomitaCoordinate := by
  intro u v huv c d
  change inner ℂ (lp.single (E := fun _ : List (κ × Bool) => ℂ) 2 (fockTomitaWord u) c)
    (lp.single 2 (fockTomitaWord v) d) = 0
  rw [lp.inner_single_left, lp.single_apply_ne]
  · simp
  · exact fun h => huv (fockTomitaWord_involutive.injective h)

def fockTomitaPermutationIsometry : CircularFockSpace κ →ₗᵢ[ℂ] CircularFockSpace κ :=
  fockTomitaCoordinate_orthogonal.linearIsometry

def fockTomita : CircularFockSpace κ →L⋆[ℂ] CircularFockSpace κ :=
  fockTomitaPermutationIsometry.toContinuousLinearMap.comp (starL ℂ).toContinuousLinearMap

theorem fockStar_single (w : List (κ × Bool)) (c : ℂ) :
    star (lp.single (E := fun _ : List (κ × Bool) => ℂ) 2 w c) = lp.single 2 w (star c) := by
  apply lp.ext
  funext v
  by_cases h : v = w <;> simp [lp.single_apply, Pi.single_apply, lp.star_apply, h]

theorem fockTomita_single (w : List (κ × Bool)) (c : ℂ) :
    fockTomita (lp.single (E := fun _ : List (κ × Bool) => ℂ) 2 w c) =
      lp.single 2 (fockTomitaWord w) (star c) := by
  change fockTomitaPermutationIsometry (star (lp.single 2 w c)) = _
  rw [fockStar_single]
  exact OrthogonalFamily.linearIsometry_apply_single fockTomitaCoordinate_orthogonal (star c)

theorem fockTomita_involutive : Function.Involutive (fockTomita (κ := κ)) := by
  have h : (fockTomita (κ := κ)).comp fockTomita = ContinuousLinearMap.id ℂ (CircularFockSpace κ) := by
    apply fockOperator_ext_single
    intro w c
    simp only [ContinuousLinearMap.comp_apply, fockTomita_single, fockTomitaWord_involutive w,
      star_star, ContinuousLinearMap.id_apply]
  intro ξ
  exact congrArg (fun T : CircularFockSpace κ →L[ℂ] CircularFockSpace κ => T ξ) h

theorem fockTomita_norm (ξ : CircularFockSpace κ) : ‖fockTomita ξ‖ = ‖ξ‖ := by
  change ‖fockTomitaPermutationIsometry (star ξ)‖ = _
  rw [LinearIsometry.norm_map, norm_star]

theorem fockTomita_vacuum : fockTomita (fockVacuum (α := κ × Bool)) = fockVacuum := by
  simpa only [fockVacuum, fockBasis, fockTomitaWord, List.reverse_nil, List.map_nil, star_one] using
    fockTomita_single ([] : List (κ × Bool)) 1

theorem fockStar_inner (ξ ψ : CircularFockSpace κ) :
    inner ℂ (star ξ) (star ψ) = star (inner ℂ ξ ψ) := by
  simp only [lp.inner_eq_tsum, lp.star_apply, RCLike.inner_apply, Complex.star_def,
    Complex.conj_conj, Complex.conj_tsum, map_mul]

theorem fockTomita_inner (ξ ψ : CircularFockSpace κ) :
    inner ℂ (fockTomita ξ) (fockTomita ψ) = star (inner ℂ ξ ψ) := by
  change inner ℂ (fockTomitaPermutationIsometry (star ξ))
    (fockTomitaPermutationIsometry (star ψ)) = _
  rw [LinearIsometry.inner_map_map, fockStar_inner]

theorem fockTomita_inner_swap (ξ ψ : CircularFockSpace κ) :
    inner ℂ ξ (fockTomita ψ) = inner ℂ ψ (fockTomita ξ) := by
  have h := fockTomita_inner (fockTomita ξ) ψ
  rw [fockTomita_involutive] at h
  exact h.trans (inner_conj_symm (𝕜 := ℂ) _ _)

end EllipticLaw.Section4
