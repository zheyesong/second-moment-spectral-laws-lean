module

public import EllipticLaw.Appendix.PairResolventBlockIntegration
public import EllipticLaw.Appendix.ResolventBlockAveraging
public import EllipticLaw.Appendix.ReciprocalPairResampling
public import EllipticLaw.Appendix.ResolventCovariance

/-! # Approximate integration by parts under the actual reciprocal sampling law -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem continuous_pairLaw_hermitianPairAtom (P : PairLaw) {n : ℕ} (i j : Fin n) :
    Continuous (fun x => hermitianPairAtom i j (P.U x) (P.V x)) := by
  let L1 : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ := (Matrix.singleLinearMap ℂ i j).toContinuousLinearMap
  let L2 : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ := (Matrix.singleLinearMap ℂ j i).toContinuousLinearMap
  exact hermitizationLinear.toContinuousLinearMap.continuous.comp
    ((L1.continuous.comp P.U.toContinuousLinearMap.continuous).add
      (L2.continuous.comp P.V.toContinuousLinearMap.continuous))

theorem reciprocal_pair_integration (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) (f : Coordinates P.dim → ℂ) (hfc : Continuous f)
    (hf0 : (∫ x, f x ∂P.law) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂P.law, ‖f x‖ ≤ M) (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M)
    (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M) {ξ : ℂ} (hξ : 0 < ξ.im) :
    let r := Real.sqrt (S e.1.1 e.1.2)
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    let C := (S e.1.1 e.1.2:ℂ) •
      (∫ x, f x • hermitianPairAtom e.1.1 e.1.2 (P.U x) (P.V x) ∂P.law)
    ‖(∫ w, (-(r:ℂ)*f (w.2 e)) • R w ∂sampleMeasure P D n)+
      (∫ w, R w*C*R w ∂sampleMeasure P D n)‖ ≤
      48*M^3*(S e.1.1 e.1.2)*r/ξ.im^3 := by
  intro r R C
  let H := fun w => hermitization (Matrix.scalar (Fin n) z-
    reciprocalMatrix P D S (replacePairSample P D e w 0))
  let W := fun x => (-(r:ℂ)) • hermitianPairAtom e.1.1 e.1.2 (P.U x) (P.V x)
  let a := fun x => -(r:ℂ)*f x
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=S e.1.1 e.1.2 := Real.sq_sqrt (hS _ _)
  have hWc : Continuous W := by
    simpa only [W,Pi.smul_apply] using!
      (continuous_pairLaw_hermitianPairAtom P e.1.1 e.1.2).const_smul (-(r:ℂ))
  have hW : ∀ x, (W x).IsHermitian := fun x =>
    (hermitianPairAtom_isHermitian _ _ _ _).smul (by simp [IsSelfAdjoint])
  have hac : Continuous a := continuous_const.mul hfc
  have ha0 : (∫ x, a x ∂P.law)=0 := by dsimp [a]; rw [integral_const_mul,hf0,mul_zero]
  have ha : ∀ᵐ x ∂P.law, ‖a x‖ ≤ r*M := by
    filter_upwards [hf] with x hx
    simpa only [a,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using!
      mul_le_mul_of_nonneg_left hx hr
  have hbound : ∀ᵐ x ∂P.law, ‖W x‖ ≤ 4*r*M := by
    filter_upwards [hu,hv] with x hx hy
    dsimp only [W]
    rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    have hh := hermitianPairAtom_norm_le e.1.1 e.1.2 (P.U x) (P.V x)
    have hh' : ‖hermitianPairAtom e.1.1 e.1.2 (P.U x) (P.V x)‖ ≤ 4*M := by nlinarith
    exact (mul_le_mul_of_nonneg_left hh' hr).trans_eq (by ring)
  have hRcont : Continuous R := continuous_reciprocal_hermitianResolvent P D S z hξ.ne'
  have hreplace := replacePairSample_continuous P D e
  have heR : (fun p : SampleSpace P D n × Coordinates P.dim =>
      hermitianResolvent (H p.1+W p.2) ξ) =
      (fun p => R (replacePairSample P D e p.1 p.2)) := by
    funext p
    rw [← hermitization_replacePairSample P D S hsym e z p.1 p.2]
  have hRprod : AEStronglyMeasurable (fun p : SampleSpace P D n × Coordinates P.dim =>
      hermitianResolvent (H p.1+W p.2) ξ) ((sampleMeasure P D n).prod P.law) := by
    rw [heR]
    exact (hRcont.comp hreplace).aestronglyMeasurable
  have hRfib : ∀ w, AEStronglyMeasurable (fun x => hermitianResolvent (H w+W x) ξ) P.law := by
    intro w
    have he : (fun x => hermitianResolvent (H w+W x) ξ) =
        (fun x => R (replacePairSample P D e w x)) := by
      funext x
      exact congrFun heR (w,x)
    rw [he]
    exact (hRcont.comp (hreplace.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hh := bounded_resolvent_block_averaged (sampleMeasure P D n) P.law H
    (fun w => hermitization_isHermitian _) W hWc.aestronglyMeasurable hW a
    hac.aestronglyMeasurable ha0 (mul_nonneg hr hM) (by positivity) ha hbound hξ hRprod hRfib
  have hC : (∫ x, a x • W x ∂P.law) = C := by
    dsimp only [a,W,C]
    rw [scaled_pair_atom_covariance,hr2]
  dsimp only at hh
  rw [hC] at hh
  have heRp (p : SampleSpace P D n × Coordinates P.dim) :
      hermitianResolvent (H p.1+W p.2) ξ=R (replacePairSample P D e p.1 p.2) := congrFun heR p
  simp_rw [heRp] at hh
  have hMP := replacePairSample_measurePreserving P D e
  have hlabel : Continuous (fun w : SampleSpace P D n => a (w.2 e)) :=
    hac.comp ((continuous_apply e).comp continuous_snd)
  have hleft := integral_comp_measurePreserving hMP
    (g := fun w => a (w.2 e) • R w) (hlabel.smul hRcont).aestronglyMeasurable
  have hright := integral_comp_measurePreserving hMP
    ((hRcont.mul continuous_const).mul hRcont).aestronglyMeasurable
      (g := fun w => R w*C*R w)
  have hleft' : (∫ p : SampleSpace P D n × Coordinates P.dim,
      a p.2 • R (replacePairSample P D e p.1 p.2) ∂(sampleMeasure P D n).prod P.law) =
      ∫ w, a (w.2 e) • R w ∂sampleMeasure P D n := by
    simpa only [Pi.smul_apply,replacePairSample,Function.update_self] using! hleft
  rw [hleft',hright] at hh
  apply hh.trans_eq
  congr 1
  calc
    3*(r*M)*(4*r*M)^2 = 48*M^3*(r^2)*r := by ring
    _ = _ := by rw [hr2]

theorem reciprocal_pair_integration_entry (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j=S j i)
    (e : UpperEdge n) (z : ℂ) (f : Coordinates P.dim → ℂ) (hfc : Continuous f)
    (hf0 : (∫ x, f x ∂P.law) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂P.law, ‖f x‖ ≤ M) (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M)
    (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M) {ξ : ℂ} (hξ : 0 < ξ.im)
    (p q : Fin n ⊕ Fin n) :
    let r := Real.sqrt (S e.1.1 e.1.2)
    let R := fun w => hermitianResolvent
      (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ
    let C := (S e.1.1 e.1.2:ℂ) •
      (∫ x, f x • hermitianPairAtom e.1.1 e.1.2 (P.U x) (P.V x) ∂P.law)
    ‖(∫ w, (-(r:ℂ)*f (w.2 e))*R w p q ∂sampleMeasure P D n)+
      (∫ w, (R w*C*R w) p q ∂sampleMeasure P D n)‖ ≤
      48*M^3*(S e.1.1 e.1.2)*r/ξ.im^3 := by
  intro r R C
  let a := fun w : SampleSpace P D n => -(r:ℂ)*f (w.2 e)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hRcont : Continuous R := continuous_reciprocal_hermitianResolvent P D S z hξ.ne'
  have hac : Continuous a := continuous_const.mul
    (hfc.comp ((continuous_apply e).comp continuous_snd))
  have heval : MeasurePreserving (fun w : SampleSpace P D n => w.2 e)
      (sampleMeasure P D n) P.law :=
    (measurePreserving_eval (fun _ : UpperEdge n => P.law) e).comp measurePreserving_snd
  have ha : ∀ᵐ w ∂sampleMeasure P D n, ‖a w‖ ≤ r*M := by
    filter_upwards [heval.quasiMeasurePreserving.ae hf] with w hw
    simpa only [a,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using!
      mul_le_mul_of_nonneg_left hw hr
  have hp := bounded_matrix_products_integrable (sampleMeasure P D n) a R
    hac.aestronglyMeasurable hRcont.aestronglyMeasurable (mul_nonneg hr hM)
    (show 0 ≤ 1/ξ.im by positivity) ha
    (fun w => hermitianResolvent_norm_le _ (hermitization_isHermitian _) hξ) C
  have h1 := (matrixEntryCLM p q).integral_comp_comm hp.1
  have h2 := (matrixEntryCLM p q).integral_comp_comm hp.2
  simp only [matrixEntryCLM_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2
  have hh := reciprocal_pair_integration P D S hS hsym e z f hfc hf0 hM hf hu hv hξ
  dsimp only at hh
  have he : ((∫ w, a w • R w ∂sampleMeasure P D n)+
      (∫ w, R w*C*R w ∂sampleMeasure P D n)) p q =
      (∫ w, a w*R w p q ∂sampleMeasure P D n)+
      (∫ w, (R w*C*R w) p q ∂sampleMeasure P D n) := by
    rw [Matrix.add_apply,← h1,← h2]
  rw [← he]
  exact (matrix_entry_norm_le_operator _ p q).trans hh

end EllipticLaw
