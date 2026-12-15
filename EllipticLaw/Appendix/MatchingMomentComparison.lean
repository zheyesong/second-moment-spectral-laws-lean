module

public import EllipticLaw.Appendix.MatchingRowDeviation

/-! # Quantitative comparison of matching cavity moments with Catalan moments -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def catalanMoment (b : ℝ) (n : ℕ) : ℝ := (catalan n : ℝ) * b ^ n

@[simp] theorem catalanMoment_zero (b : ℝ) : catalanMoment b 0 = 1 := by simp [catalanMoment]

theorem catalanMoment_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ catalanMoment b n := by
  unfold catalanMoment
  positivity

theorem catalanMoment_le_catalan {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    catalanMoment b n ≤ (catalan n : ℝ) := by
  unfold catalanMoment
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hb hb1)

theorem catalanMoment_succ (b : ℝ) (n : ℕ) :
    catalanMoment b (n + 1) = b * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      catalanMoment b p.1 * catalanMoment b p.2 :=
  (catalan_weighted_convolution b n).symm

theorem catalan_error_convolution (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((catalan p.2 : ℝ) * ((p.1 : ℝ) * (catalan p.1 : ℝ)) +
      (catalan p.1 : ℝ) * ((p.2 : ℝ) * (catalan p.2 : ℝ)) +
      (catalan p.1 : ℝ) * (catalan p.2 : ℝ))) = (n + 1 : ℝ) * (catalan (n + 1) : ℝ) := by
  have he : (catalan (n + 1) : ℝ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (catalan p.1 : ℝ) * (catalan p.2 : ℝ) := by
    rw [catalan_succ']
    simp only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (n + 1 : ℝ) * ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : (p.1 : ℝ) + (p.2 : ℝ) = n := by
        exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hp']
      ring
    _ = _ := by rw [← Finset.mul_sum, ← he]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem matchingCavityMoment_le_catalan_one (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (J : Finset ι) (i : ι) (n : ℕ) :
    matchingCavityMoment S ρ J i n ≤ (catalan n : ℝ) :=
  (matchingCavityMoment_le_catalan S hS hsym hrow ρ hρ J i n).trans
    (catalanMoment_le_catalan hρ hρ1 n)

theorem matchingCavityMoment_catalan_error (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε)
    (L n : ℕ) (J : Finset ι) (i : ι) (hi : i ∈ J) (hbudget : Jᶜ.card + n ≤ L) :
    |matchingCavityMoment S ρ J i n - catalanMoment b n| ≤
      (n : ℝ) * (catalan n : ℝ) *
        profileErrorEnvelope S (matchingMomentRowError S ρ b ε L) n i := by
  classical
  let d := matchingMomentRowError S ρ b ε L
  have hd : ∀ i, 0 ≤ d i := matchingMomentRowError_nonneg S ρ b hε L
  induction n using Nat.strong_induction_on generalizing J i with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let F := profileErrorEnvelope S d (n + 1) i
      have hF : 0 ≤ F := profileErrorEnvelope_nonneg S hS d hd (n + 1) i
      have hrowError : |ρ * (∑ j ∈ J.erase i, S i j) - b| ≤ F := by
        have hcard : (J.erase i)ᶜ.card ≤ L := by
          rw [card_compl_erase_of_mem J hi]
          omega
        exact (profile_deleted_row_deviation_budget S hS hρ hρ1 hε hbound
          (J.erase i) i L hcard).trans (rowError_le_profileErrorEnvelope S hS d hd (n + 1) i)
      have hterm (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
          |ρ * matchingCavityMoment S ρ J i p.1 *
              (∑ j ∈ J.erase i, S i j * matchingCavityMoment S ρ (J.erase i) j p.2) -
            b * catalanMoment b p.1 * catalanMoment b p.2| ≤
          ((catalan p.2 : ℝ) * ((p.1 : ℝ) * (catalan p.1 : ℝ)) +
            (catalan p.1 : ℝ) * ((p.2 : ℝ) * (catalan p.2 : ℝ)) +
            (catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * F := by
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hA : |matchingCavityMoment S ρ J i p.1 - catalanMoment b p.1| ≤
            ((p.1 : ℝ) * (catalan p.1 : ℝ)) * F := by
          have hh := ih p.1 (by omega) J i hi (by omega)
          have hE : profileErrorEnvelope S d p.1 i ≤ F :=
            profileErrorEnvelope_mono S hS d hd (by omega) i
          exact hh.trans (mul_le_mul_of_nonneg_left hE (by positivity))
        have hB : (∑ j ∈ J.erase i, S i j *
            |matchingCavityMoment S ρ (J.erase i) j p.2 - catalanMoment b p.2|) ≤
            ((p.2 : ℝ) * (catalan p.2 : ℝ)) * F := by
          calc
            _ ≤ ∑ j ∈ J.erase i, S i j * (((p.2 : ℝ) * (catalan p.2 : ℝ)) *
                profileErrorEnvelope S d p.2 j) := by
              apply Finset.sum_le_sum
              intro j hj
              apply mul_le_mul_of_nonneg_left _ (hS i j)
              apply ih p.2 (by omega) (J.erase i) j hj
              rw [card_compl_erase_of_mem J hi]
              omega
            _ = ((p.2 : ℝ) * (catalan p.2 : ℝ)) *
                (∑ j ∈ J.erase i, S i j * profileErrorEnvelope S d p.2 j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ ≤ ((p.2 : ℝ) * (catalan p.2 : ℝ)) *
                profileErrorEnvelope S d (p.2 + 1) i :=
              mul_le_mul_of_nonneg_left
                (profileErrorEnvelope_weighted_subsum S hS d hd p.2 i (J.erase i)) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (profileErrorEnvelope_mono S hS d hd (by omega) i) (by positivity)
        have hpError := abs_scaled_cavity_product_sub S hS hrow (J.erase i) i
          (fun j => matchingCavityMoment S ρ (J.erase i) j p.2)
          (ρ := ρ) (b := b) (A := matchingCavityMoment S ρ J i p.1)
          (a := catalanMoment b p.1) (t := catalanMoment b p.2)
          (C := (catalan p.1 : ℝ)) (D := (catalan p.2 : ℝ)) hρ hρ1
          (fun j hj => matchingCavityMoment_nonneg S hS hsym ρ hρ (J.erase i) j p.2)
          (fun j hj => matchingCavityMoment_le_catalan_one S hS hsym hrow hρ hρ1 (J.erase i) j p.2)
          (catalanMoment_nonneg hb p.1) (catalanMoment_le_catalan hb hb1 p.1)
          (catalanMoment_nonneg hb p.2) (catalanMoment_le_catalan hb hb1 p.2)
        apply hpError.trans
        calc
          _ ≤ (catalan p.2 : ℝ) * (((p.1 : ℝ) * (catalan p.1 : ℝ)) * F) +
              (catalan p.1 : ℝ) * (((p.2 : ℝ) * (catalan p.2 : ℝ)) * F) +
              (catalan p.1 : ℝ) * (catalan p.2 : ℝ) * F := by
            gcongr
          _ = _ := by ring
      have hdiff : matchingCavityMoment S ρ J i (n + 1) - catalanMoment b (n + 1) =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (ρ * matchingCavityMoment S ρ J i p.1 *
              (∑ j ∈ J.erase i, S i j * matchingCavityMoment S ρ (J.erase i) j p.2) -
              b * catalanMoment b p.1 * catalanMoment b p.2) := by
        rw [matchingCavityMoment_succ S hsym ρ J i hi, catalanMoment_succ, Finset.sum_sub_distrib]
        congr 1 <;> (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp; ring)
      rw [hdiff]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ((catalan p.2 : ℝ) * ((p.1 : ℝ) * (catalan p.1 : ℝ)) +
              (catalan p.1 : ℝ) * ((p.2 : ℝ) * (catalan p.2 : ℝ)) +
              (catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * F := Finset.sum_le_sum hterm
        _ = (n + 1 : ℝ) * (catalan (n + 1) : ℝ) * F := by
          rw [← Finset.sum_mul, catalan_error_convolution]
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; rfl

theorem matchingCavityMoment_total_error (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε) (k : ℕ) :
    (∑ i, |matchingCavityMoment S ρ Finset.univ i k - catalanMoment b k|) ≤
      (k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ) *
        ((∑ i, profileRowDeviation S ρ b i) + (Fintype.card ι : ℝ) * k * ε) := by
  classical
  let d := matchingMomentRowError S ρ b ε k
  have hd := matchingMomentRowError_nonneg S ρ b hε k
  have hsumd : (∑ i, d i) =
      (∑ i, profileRowDeviation S ρ b i) + (Fintype.card ι : ℝ) * k * ε := by
    simp only [d, matchingMomentRowError, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  calc
    _ ≤ ∑ i, (k : ℝ) * (catalan k : ℝ) * profileErrorEnvelope S d k i := by
      apply Finset.sum_le_sum
      intro i hi
      exact matchingCavityMoment_catalan_error S hS hsym hrow hρ hρ1 hb hb1 hε hbound k k
        Finset.univ i (Finset.mem_univ i) (by simp)
    _ = (k : ℝ) * (catalan k : ℝ) * (∑ i, profileErrorEnvelope S d k i) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (k : ℝ) * (catalan k : ℝ) * ((k + 1 : ℝ) * ∑ i, d i) :=
      mul_le_mul_of_nonneg_left
        (profileErrorEnvelope_sum_le S hS (profile_column_sum_le_of_symmetric S hsym hrow) d hd k)
        (by positivity)
    _ = _ := by rw [hsumd]; ring

theorem matchingCavityMoment_mean_error (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hsym : ∀ i j, S i j = S j i) (hrow : ∀ i, ∑ j, S i j ≤ 1)
    {ρ b ε : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε) (hι : 0 < Fintype.card ι) (k : ℕ) :
    (∑ i, |matchingCavityMoment S ρ Finset.univ i k - catalanMoment b k|) / Fintype.card ι ≤
      (k : ℝ) * (catalan k : ℝ) * (k + 1 : ℝ) *
        ((∑ i, profileRowDeviation S ρ b i) / Fintype.card ι + k * ε) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hι.ne'
  have hh := div_le_div_of_nonneg_right
    (matchingCavityMoment_total_error S hS hsym hrow hρ hρ1 hb hb1 hε hbound k)
    (show (0 : ℝ) ≤ Fintype.card ι by positivity)
  apply hh.trans_eq
  field_simp

end EllipticLaw
