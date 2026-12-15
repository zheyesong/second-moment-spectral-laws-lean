module

public import EllipticLaw.Appendix.ActiveGramKernel
public import EllipticLaw.Appendix.CycleProducts

/-!
# Appendix A.1: Gram factors under independent cycle reversal

The common profile and transposition factors can be extracted before summing
orientations. The remaining factors group by long cycles.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {n : ℕ}

def upperReversalFactor (κ : ℂ) (σ : Equiv.Perm (Fin n))
    (F G : Finset (Equiv.Perm (Fin n))) (e : UpperEdge n) : ℂ :=
  if σ e.1.2 = e.1.1 then
    (if σ (σ e.1.2) ≠ e.1.2 then
      orientationGramFactor (fun _ => κ) F G (σ.cycleOf e.1.2) else 1) else 1

def lowerReversalFactor (κ : ℂ) (σ : Equiv.Perm (Fin n))
    (F G : Finset (Equiv.Perm (Fin n))) (e : UpperEdge n) : ℂ :=
  if σ e.1.1 = e.1.2 then
    (if σ (σ e.1.1) ≠ e.1.1 then
      orientationGramFactor (fun _ => conj κ) F G (σ.cycleOf e.1.1) else 1) else 1

theorem SupportCompatible.reversed_pair_kernel (P : PairLaw) (S : Profile (Fin n))
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)} (hσ : SupportCompatible σ B)
    (F G : Finset (Equiv.Perm (Fin n))) (e : UpperEdge n) :
    (if Sum.inr e ∈ B then supportPairKernel P S (cycleReversal σ F) (cycleReversal σ G) e else 1) =
      (if Sum.inr e ∈ B then supportPairKernel P S σ σ e else 1) *
        upperReversalFactor P.kappa σ F G e * lowerReversalFactor P.kappa σ F G e := by
  by_cases he : Sum.inr e ∈ B
  · have hsel := (hσ.2 e).1 he
    by_cases hu : σ e.1.2 = e.1.1
    · by_cases hl : σ e.1.1 = e.1.2
      · have htf : σ (σ e.1.1) = e.1.1 := by rw [hl, hu]
        have hts : σ (σ e.1.2) = e.1.2 := by rw [hu, hl]
        have hFf := (cycleReversal_eq_on_involution_vertex σ F _ htf).trans hl
        have hFs := (cycleReversal_eq_on_involution_vertex σ F _ hts).trans hu
        simp [he, supportPairKernel, hu, hl, hFf, hFs,
          upperReversalFactor, lowerReversalFactor]
      · have hc : σ.cycleOf e.1.1 = σ.cycleOf e.1.2 := by
          have h := σ.cycleOf_self_apply e.1.2
          rwa [hu] at h
        have hiu : σ.symm e.1.2 ≠ e.1.1 := by
          intro h
          exact hl (σ.symm_apply_eq.mp h).symm
        have hil : σ.symm e.1.1 = e.1.2 := σ.symm_apply_eq.mpr hu.symm
        by_cases hf : σ.cycleOf e.1.2 ∈ F <;> by_cases hg : σ.cycleOf e.1.2 ∈ G <;>
          simp [he, supportPairKernel, cycleReversal_apply, hc, hf, hg, hu, hl, hiu, hil,
            upperReversalFactor, lowerReversalFactor, orientationGramFactor]
    · have hl := hsel.resolve_left hu
      have hc : σ.cycleOf e.1.2 = σ.cycleOf e.1.1 := by
        have h := σ.cycleOf_self_apply e.1.1
        rwa [hl] at h
      have hiu : σ.symm e.1.2 = e.1.1 := σ.symm_apply_eq.mpr hl.symm
      have hil : σ.symm e.1.1 ≠ e.1.2 := by
        intro h
        exact hu (σ.symm_apply_eq.mp h).symm
      by_cases hf : σ.cycleOf e.1.1 ∈ F <;> by_cases hg : σ.cycleOf e.1.1 ∈ G <;>
        simp [he, supportPairKernel, cycleReversal_apply, hc, hf, hg, hu, hl, hiu, hil,
          upperReversalFactor, lowerReversalFactor, orientationGramFactor]
  · have hiff := (hσ.2 e).2 he
    by_cases hu : σ e.1.2 = e.1.1
    · have hl := hiff.mp hu
      simp [he, upperReversalFactor, lowerReversalFactor, hu, hl]
    · have hl : σ e.1.1 ≠ e.1.2 := fun h => hu (hiff.mpr h)
      simp [he, upperReversalFactor, lowerReversalFactor, hu, hl]

theorem SupportCompatible.activeGramKernel_reversal_edge_factors (P : PairLaw)
    (S : Profile (Fin n)) {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (F G : Finset (Equiv.Perm (Fin n))) :
    activeGramKernel P S B (cycleReversal σ F) (cycleReversal σ G) =
      activeGramKernel P S B σ σ * (∏ e, upperReversalFactor P.kappa σ F G e) *
        ∏ e, lowerReversalFactor P.kappa σ F G e := by
  unfold activeGramKernel
  simp_rw [hσ.reversed_pair_kernel P S F G]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem upperReversalFactor_product (κ : ℂ) (σ : Equiv.Perm (Fin n))
    (F G : Finset (Equiv.Perm (Fin n))) :
    (∏ e, upperReversalFactor κ σ F G e) =
      ∏ i, if _h : σ i < i then
        (if σ (σ i) ≠ i then orientationGramFactor (fun _ => κ) F G (σ.cycleOf i) else 1) else 1 := by
  exact (prod_upper_selection σ (fun e : UpperEdge n =>
    if σ (σ e.1.2) ≠ e.1.2 then
      orientationGramFactor (fun _ => κ) F G (σ.cycleOf e.1.2) else 1)).symm

theorem lowerReversalFactor_product (κ : ℂ) (σ : Equiv.Perm (Fin n))
    (F G : Finset (Equiv.Perm (Fin n))) :
    (∏ e, lowerReversalFactor κ σ F G e) =
      ∏ i, if _h : i < σ i then
        (if σ (σ i) ≠ i then orientationGramFactor (fun _ => conj κ) F G (σ.cycleOf i) else 1) else 1 := by
  exact (prod_lower_selection σ (fun e : UpperEdge n =>
    if σ (σ e.1.1) ≠ e.1.1 then
      orientationGramFactor (fun _ => conj κ) F G (σ.cycleOf e.1.1) else 1)).symm

theorem reversal_vertex_factor (κ : ℂ) (σ : Equiv.Perm (Fin n))
    (F G : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    ((if _h : σ i < i then
      (if σ (σ i) ≠ i then orientationGramFactor (fun _ => κ) F G (σ.cycleOf i) else 1) else 1) *
      (if _h : i < σ i then
      (if σ (σ i) ≠ i then orientationGramFactor (fun _ => conj κ) F G (σ.cycleOf i) else 1) else 1)) =
      if σ (σ i) ≠ i then vertexOrientationFactor κ σ F G i else 1 := by
  by_cases ht : σ (σ i) = i
  · simp [ht]
  · have hn : σ i ≠ i := by intro h; exact ht (by rw [h, h])
    rcases lt_or_gt_of_ne hn with hu | hl
    · simp [ht, hu, not_lt_of_ge hu.le, vertexOrientationFactor, orientedVertexCovariance]
    · simp [ht, hl, not_lt_of_ge hl.le, vertexOrientationFactor, orientedVertexCovariance]

/-- The two orientation choices factor independently over the long cycles. -/
theorem SupportCompatible.activeGramKernel_reversal_cycle_factors (P : PairLaw)
    (S : Profile (Fin n)) {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (F G : Finset (Equiv.Perm (Fin n))) :
    activeGramKernel P S B (cycleReversal σ F) (cycleReversal σ G) =
      activeGramKernel P S B σ σ *
        ∏ c ∈ longCycleFactors σ, orientationGramFactor (cycleCorrelation P.kappa) F G c := by
  rw [hσ.activeGramKernel_reversal_edge_factors P S F G,
    upperReversalFactor_product, lowerReversalFactor_product, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp_rw [reversal_vertex_factor, product_long_cycle_vertexOrientationFactors]

end EllipticLaw
