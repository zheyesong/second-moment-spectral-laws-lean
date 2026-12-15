module

public import EllipticLaw.Appendix.InducedProfiles
public import EllipticLaw.Appendix.PermanentEntropy

/-! # Appendix A.2: concrete trial matrices on good complementary subsets -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def inducedTrial (S : Profile ι) (t δ ε : ℝ) (I : Finset ι) : Profile I :=
  diagonalCompletion (trialOffDiagonal (inducedProfile S I) (inducedGoodRows S t δ I) (t + δ + ε))

theorem inducedTrial_stochastic (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε : ℝ) (hε : 0 ≤ ε) (hc : 0 < t + δ + ε) (I : Finset ι) :
    SymmetricStochastic (inducedTrial S t δ ε I) := by
  apply trial_matrix_stochastic _ (inducedProfile_nonneg S hS.nonneg I)
    (inducedProfile_symmetric S hS.symmetric I) _ hc
  intro i hi
  exact (induced_good_row_upper S t δ I i hi).trans (by linarith)

theorem inducedTrial_supported (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (t δ ε : ℝ) (hε : 0 < ε) (I : Finset ι) :
    ∀ i j : I, addDiagonal (inducedProfile S I) (fun _ => ε) i j = 0 →
      inducedTrial S t δ ε I i j = 0 := by
  have h := trial_matrix_supported_by_repair (inducedProfile S I) (inducedProfile_nonneg S hS I)
    (inducedGoodRows S t δ I) (t + δ + ε) hε
  unfold inducedTrial
  convert! h using 1
  congr!

theorem inducedTrial_diagonal_mass (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε β : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) (hc : 0 < t + δ + ε)
    (hdiag : ∀ i, S i i ≤ ε) (I : Finset ι)
    (hbad : ((goodRowsForSubset S t δ I)ᶜ.card : ℝ) ≤ β * Fintype.card ι) :
    Matrix.trace (inducedTrial S t δ ε I) ≤ (Fintype.card ι : ℝ) *
      (β + (2 * (δ + ε) + β) / (t + δ + ε)) := by
  have h := trial_diagonal_mass_bound (inducedProfile S I) (inducedProfile_nonneg S hS.nonneg I)
    (inducedProfile_col_le_one S hS I) (inducedGoodRows S t δ I) t δ ε (t + δ + ε) hc
    (by linarith) (induced_good_row_lower S t δ I) (fun i => hdiag i)
  have hmass : Matrix.trace (inducedTrial S t δ ε I) ≤ ((inducedGoodRows S t δ I)ᶜ.card : ℝ) +
      (2 * (Fintype.card I : ℝ) * (δ + ε) + ((inducedGoodRows S t δ I)ᶜ.card : ℝ)) / (t + δ + ε) := by
    convert! h using 1
    ring
  have hd' : ((inducedGoodRows S t δ I)ᶜ.card : ℝ) ≤ ((goodRowsForSubset S t δ I)ᶜ.card : ℝ) := by
    exact_mod_cast inducedGoodRows_bad_card S t δ I
  have hd : ((inducedGoodRows S t δ I)ᶜ.card : ℝ) ≤ β * Fintype.card ι :=
    hd'.trans hbad
  have hN : (Fintype.card I : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le (fun i => i ∈ I)
  have hnum : 2 * (Fintype.card I : ℝ) * (δ + ε) + ((inducedGoodRows S t δ I)ᶜ.card : ℝ) ≤
      2 * (Fintype.card ι : ℝ) * (δ + ε) + β * Fintype.card ι := by
    nlinarith
  calc
    _ ≤ _ := hmass
    _ ≤ β * Fintype.card ι +
        (2 * (Fintype.card ι : ℝ) * (δ + ε) + β * Fintype.card ι) / (t + δ + ε) :=
      add_le_add hd (div_le_div_of_nonneg_right hnum hc.le)
    _ = _ := by ring

theorem goodComplement_inducedTrial_diagonal_mass [Nonempty ι]
    (S : Profile ι) (hS : SymmetricStochastic S) (p : unitInterval) (hp₁ : (p : ℝ) < 1)
    {δ β ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hdiag : ∀ i, S i i ≤ ε)
    (J : Finset ι) (hJ : J ∈ goodSubsetFamily S p δ β) :
    Matrix.trace (inducedTrial S (1 - p) δ ε Jᶜ) ≤ (Fintype.card ι : ℝ) *
      (β + (2 * (δ + ε) + β) / (1 - p + δ + ε)) := by
  apply inducedTrial_diagonal_mass S hS (1 - p) δ ε β hδ hε (by linarith) hdiag Jᶜ
  rw [goodRows_complement S hS]
  exact (goodSubsetFamily_properties S p δ β J hJ).2.le

set_option maxHeartbeats 1000000 in
theorem inducedTrial_entropy_lower (S : Profile ι) (hS : SymmetricStochastic S)
    (t δ ε : ℝ) (hε : 0 < ε) (hc : 0 < t + δ + ε) (I : Finset ι) :
    Matrix.trace (inducedTrial S t δ ε I) * (Real.log ε - 1) +
      ((I.card : ℝ) - Matrix.trace (inducedTrial S t δ ε I)) * (Real.log (t + δ + ε) - 1) ≤
        permanentEntropyFunctional (addDiagonal (inducedProfile S I) (fun _ => ε))
          (inducedTrial S t δ ε I) := by
  have h := trial_permanentEntropyFunctional_lower (inducedProfile S I)
    (inducedProfile_nonneg S hS.nonneg I) (inducedProfile_symmetric S hS.symmetric I)
    (inducedGoodRows S t δ I) (c := t + δ + ε) (ε := ε) hc hε
    (fun i hi => (induced_good_row_upper S t δ I i hi).trans (by linarith))
  simp only [Fintype.card_coe] at h
  unfold inducedTrial
  convert! h using 1 <;> congr!

end EllipticLaw
