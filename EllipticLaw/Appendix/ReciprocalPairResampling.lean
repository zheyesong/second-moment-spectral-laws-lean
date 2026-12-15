module

public import EllipticLaw.Appendix.CoordinateResampling
public import EllipticLaw.Appendix.EuclideanMatrixSampling
public import EllipticLaw.Appendix.SparseHermitianBlocks

/-! # Removing and resampling one actual reciprocal pair -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def replacePairSample (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (e : UpperEdge n)
    (w : SampleSpace P D n) (x : Coordinates P.dim) : SampleSpace P D n :=
  (w.1,Function.update w.2 e x)

def pairCoordinateSample (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (e : UpperEdge n)
    (x : Coordinates P.dim) : SampleSpace P D n := (0,Pi.single e x)

theorem replacePairSample_continuous (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (e : UpperEdge n) : Continuous (fun p : SampleSpace P D n × Coordinates P.dim =>
      replacePairSample P D e p.1 p.2) := by
  apply Continuous.prodMk
  · exact continuous_fst.fst
  · apply continuous_pi
    intro f
    by_cases hf : f=e
    · simpa only [replacePairSample,hf,Function.update_self] using! continuous_snd
    · simpa only [replacePairSample,Function.update_of_ne hf] using!
        (continuous_apply f).comp continuous_fst.snd

theorem replacePairSample_measurePreserving (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (e : UpperEdge n) :
    MeasurePreserving (fun p : SampleSpace P D n × Coordinates P.dim =>
      replacePairSample P D e p.1 p.2) ((sampleMeasure P D n).prod P.law) (sampleMeasure P D n) := by
  have hc := coordinateResampling_measurePreserving (fun _ : UpperEdge n => P.law) e
  have hh := ((MeasurePreserving.id (Measure.pi (fun _ : Fin n => D.law))).prod hc).comp
    (measurePreserving_prodAssoc (Measure.pi (fun _ : Fin n => D.law))
      (Measure.pi (fun _ : UpperEdge n => P.law)) P.law)
  exact hh

theorem replacePairSample_split (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (e : UpperEdge n) (w : SampleSpace P D n) (x : Coordinates P.dim) :
    replacePairSample P D e w x = replacePairSample P D e w 0+pairCoordinateSample P D e x := by
  apply Prod.ext
  · simp [replacePairSample,pairCoordinateSample]
  · funext f
    by_cases hf : f=e <;> simp [replacePairSample,pairCoordinateSample,Pi.single_apply,hf]

theorem reciprocalMatrix_pairCoordinate (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ a b, S a b=S b a) (e : UpperEdge n)
    (x : Coordinates P.dim) :
    reciprocalMatrix P D S (pairCoordinateSample P D e x) =
      Matrix.single e.1.1 e.1.2 ((Real.sqrt (S e.1.1 e.1.2):ℂ)*P.U x)+
      Matrix.single e.1.2 e.1.1 ((Real.sqrt (S e.1.1 e.1.2):ℂ)*P.V x) := by
  ext a b
  have hij := e.2
  by_cases hab : a<b
  · by_cases he : (⟨(a,b),hab⟩ : UpperEdge n)=e
    · have ha : a=e.1.1 := congrArg (fun f : UpperEdge n => f.1.1) he
      have hb : b=e.1.2 := congrArg (fun f : UpperEdge n => f.1.2) he
      subst a
      subst b
      simp [reciprocalMatrix,pairCoordinateSample,Pi.single_apply,hab,Matrix.single_apply,
        ne_of_lt hij,ne_of_gt hij]
    · have hn : ¬ (e.1.1=a ∧ e.1.2=b) := by
        rintro ⟨ha,hb⟩
        apply he
        apply Subtype.ext
        exact Prod.ext ha.symm hb.symm
      have hr : ¬ (e.1.2=a ∧ e.1.1=b) := by
        rintro ⟨ha,hb⟩
        rw [ha,hb] at hij
        exact (lt_asymm hab hij)
      simp [reciprocalMatrix,pairCoordinateSample,Pi.single_apply,hab,he,Ne.symm he,
        Matrix.single_apply,hn,hr]
  · by_cases hba : b<a
    · by_cases he : (⟨(b,a),hba⟩ : UpperEdge n)=e
      · have ha : a=e.1.2 := congrArg (fun f : UpperEdge n => f.1.2) he
        have hb : b=e.1.1 := congrArg (fun f : UpperEdge n => f.1.1) he
        subst a
        subst b
        have hss := hsym e.1.2 e.1.1
        simp [reciprocalMatrix,pairCoordinateSample,Pi.single_apply,hab,hba,Matrix.single_apply,
          ne_of_lt hij,ne_of_gt hij,hss]
      · have hn : ¬ (e.1.2=a ∧ e.1.1=b) := by
          rintro ⟨ha,hb⟩
          apply he
          apply Subtype.ext
          exact Prod.ext hb.symm ha.symm
        have hr : ¬ (e.1.1=a ∧ e.1.2=b) := by
          rintro ⟨ha,hb⟩
          rw [ha,hb] at hij
          exact lt_asymm hba hij
        simp [reciprocalMatrix,pairCoordinateSample,Pi.single_apply,hab,hba,he,Ne.symm he,
          Matrix.single_apply,hn,hr]
    · have heq : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      have h1 : ¬ (e.1.1=a ∧ e.1.2=a) := by rintro ⟨h1,h2⟩; rw [h1,h2] at hij; exact lt_irrefl _ hij
      have h2 : ¬ (e.1.2=a ∧ e.1.1=a) := by rintro ⟨h1,h2⟩; rw [h1,h2] at hij; exact lt_irrefl _ hij
      simp [reciprocalMatrix,pairCoordinateSample,Matrix.single_apply,h1,h2]

theorem reciprocalMatrix_replacePairSample (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ a b, S a b=S b a) (e : UpperEdge n)
    (w : SampleSpace P D n) (x : Coordinates P.dim) :
    reciprocalMatrix P D S (replacePairSample P D e w x) =
      reciprocalMatrix P D S (replacePairSample P D e w 0)+
      (Real.sqrt (S e.1.1 e.1.2):ℂ) •
        (Matrix.single e.1.1 e.1.2 (P.U x)+Matrix.single e.1.2 e.1.1 (P.V x)) := by
  rw [replacePairSample_split]
  change reciprocalMatrixLinear P D S (_+_) = _
  rw [map_add]
  change reciprocalMatrix P D S (replacePairSample P D e w 0)+
    reciprocalMatrix P D S (pairCoordinateSample P D e x) = _
  rw [reciprocalMatrix_pairCoordinate P D S hsym e x]
  simp only [smul_add,Matrix.smul_single,smul_eq_mul]

theorem hermitization_real_smul (A : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) :
    hermitization ((r:ℂ) • A) = (r:ℂ) • hermitization A := by
  ext a b
  cases a <;> cases b <;> simp [hermitization,Matrix.conjTranspose_smul]

theorem hermitization_replacePairSample (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ a b, S a b=S b a) (e : UpperEdge n)
    (z : ℂ) (w : SampleSpace P D n) (x : Coordinates P.dim) :
    hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S (replacePairSample P D e w x)) =
      hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S (replacePairSample P D e w 0))+
      (-(Real.sqrt (S e.1.1 e.1.2):ℂ)) • hermitianPairAtom e.1.1 e.1.2 (P.U x) (P.V x) := by
  rw [reciprocalMatrix_replacePairSample P D S hsym e w x]
  have he : Matrix.scalar (Fin n) z-
      (reciprocalMatrix P D S (replacePairSample P D e w 0)+
      (Real.sqrt (S e.1.1 e.1.2):ℂ) •
        (Matrix.single e.1.1 e.1.2 (P.U x)+Matrix.single e.1.2 e.1.1 (P.V x))) =
      (Matrix.scalar (Fin n) z-reciprocalMatrix P D S (replacePairSample P D e w 0))-
      (Real.sqrt (S e.1.1 e.1.2):ℂ) •
        (Matrix.single e.1.1 e.1.2 (P.U x)+Matrix.single e.1.2 e.1.1 (P.V x)) := by abel
  rw [he]
  change hermitizationLinear (_-_) = _
  rw [map_sub]
  change _-hermitization ((Real.sqrt (S e.1.1 e.1.2):ℂ) •
    (Matrix.single e.1.1 e.1.2 (P.U x)+Matrix.single e.1.2 e.1.1 (P.V x))) = _
  rw [hermitization_real_smul]
  simp only [hermitianPairAtom,neg_smul,sub_eq_add_neg]
  rfl

end EllipticLaw
