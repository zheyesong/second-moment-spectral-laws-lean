module

public import EllipticLaw.Moments

/-!
# Section 3: the pressure comparison and approximation argument

The results here are conditional implications. In particular, the lower pressure
bound of Lemma 3.4 and the fourth-moment upper bound of Lemma 3.3 are explicit
hypotheses, not asserted as proved. They isolate exactly how the analytic inputs
give Proposition 3.2 and how uniform approximation passes to the original law.
-/

@[expose] public section

noncomputable section
open Filter

namespace EllipticLaw

def AsymptoticLower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, a - ε ≤ f n

def AsymptoticUpper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, f n ≤ a + ε

theorem tendsto_of_asymptotic_bounds {f : ℕ → ℝ} {a : ℝ}
    (hl : AsymptoticLower f a) (hu : AsymptoticUpper f a) :
    Tendsto f atTop (nhds a) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hl ((a - b) / 2) (by linarith)] with n hn
    linarith
  · intro b hb
    filter_upwards [hu ((b - a) / 2) (by linarith)] with n hn
    linarith

/-- Removing the fixed-height regularization in the last step of Lemma 3.3. -/
theorem remove_regularization_upper {f : ℕ → ℝ} {U : ℝ}
    (h : ∀ η > 0, AsymptoticUpper f (4 * (U + η))) :
    AsymptoticUpper f (4 * U) := by
  intro ε hε
  filter_upwards [h (ε / 8) (by linarith) (ε / 2) (by linarith)] with n hn
  linarith

/-- The asymptotic argument in Proposition 3.2, expressed in normalized logs.

`a = N⁻¹ log M_N`, `b = N⁻¹ log Z_N`, `c = N⁻¹ log E|D_N|⁴`.
The comparison `2a ≤ c` is the second/fourth moment inequality.
-/
theorem auxiliary_moment_comparison
    {a b c : ℕ → ℝ} {U : ℝ}
    (hGaussian : Tendsto (fun n => a n - b n) atTop (nhds 0))
    (hLower : AsymptoticLower b (2 * U))
    (hFourth : AsymptoticUpper c (4 * U))
    (hMoment : ∀ n, 2 * a n ≤ c n) :
    Tendsto (fun n => a n / 2) atTop (nhds U) ∧
      Tendsto (fun n => c n - 2 * a n) atTop (nhds 0) := by
  have hdiff : ∀ ε > 0, ∀ᶠ n in atTop, |a n - b n| < ε := by
    intro ε hε
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp hGaussian) ε hε
  have haLower : AsymptoticLower a (2 * U) := by
    intro ε hε
    filter_upwards [hLower (ε / 2) (by linarith), hdiff (ε / 2) (by linarith)] with n hn hd
    have := (abs_lt.mp hd).1
    linarith
  have haUpper : AsymptoticUpper a (2 * U) := by
    intro ε hε
    filter_upwards [hFourth (2 * ε) (by linarith)] with n hn
    linarith [hMoment n]
  have ha := tendsto_of_asymptotic_bounds haLower haUpper
  have hcLower : AsymptoticLower c (4 * U) := by
    intro ε hε
    filter_upwards [haLower (ε / 2) (by linarith)] with n hn
    linarith [hMoment n]
  have hc := tendsto_of_asymptotic_bounds hcLower hFourth
  constructor
  · have h := ha.div_const 2
    have heq : 2 * U / 2 = U := by ring
    rwa [heq] at h
  · have h := hc.sub (ha.const_mul 2)
    have heq : 4 * U - 2 * (2 * U) = 0 := by ring
    simpa only [heq] using h

/-- The log-ratio identity connects the numerical theorem above to `r_N`. -/
theorem momentRatio_eq {N : ℕ} {M F : ℝ} (hM : 0 < M) (hF : 0 < F) :
    momentRatio N M F = Real.log F / N - 2 * (Real.log M / N) := by
  rw [momentRatio, Real.log_div (ne_of_gt hF) (pow_ne_zero _ (ne_of_gt hM)),
    Real.log_pow]
  ring

theorem pressure_eq_half_normalized_log (N : ℕ) (M : ℝ) :
    pressure N M = (Real.log M / N) / 2 := by
  unfold pressure
  ring

/-- Proposition 3.2 as a conditional theorem in the paper's original notation.
All three nontrivial analytic inputs are visible hypotheses. -/
theorem pressure_and_ratio_of_analytic_inputs
    {M Z F : ℕ → ℝ} {U : ℝ}
    (hM : ∀ n, 0 < M n) (hMF : ∀ n, M n ^ 2 ≤ F n)
    (hReduction : Tendsto (fun n => (Real.log (M n) - Real.log (Z n)) / (n + 1))
      atTop (nhds 0))
    (hLower : AsymptoticLower (fun n => Real.log (Z n) / (n + 1)) (2 * U))
    (hFourth : AsymptoticUpper (fun n => Real.log (F n) / (n + 1)) (4 * U)) :
    Tendsto (fun n => pressure (n + 1) (M n)) atTop (nhds U) ∧
      Tendsto (fun n => momentRatio (n + 1) (M n) (F n)) atTop (nhds 0) := by
  have h := auxiliary_moment_comparison (by simpa only [sub_div] using hReduction)
    hLower hFourth (fun n => by
      simpa only [Nat.cast_add, Nat.cast_one] using
        normalized_log_moment_inequality (N := n + 1) (hM n) (hMF n))
  constructor
  · simpa only [pressure_eq_half_normalized_log, Nat.cast_add, Nat.cast_one] using h.1
  · have hF : ∀ n, 0 < F n := fun n => (sq_pos_of_pos (hM n)).trans_le (hMF n)
    simpa only [momentRatio_eq (hM _) (hF _), Nat.cast_add, Nat.cast_one] using h.2

/-- Applying (3.10) once the normalized moment ratio tends to zero. -/
theorem jensen_comparison_tendsto {e r : ℕ → ℝ} {C : ℝ}
    (he : ∀ n, 0 ≤ e n)
    (hbound : ∀ n, e n ≤ C * (Real.sqrt (r n) + r n + Real.sqrt (1 / (n + 1 : ℝ))))
    (hr : Tendsto r atTop (nhds 0)) : Tendsto e atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n => Real.sqrt (r n)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hr.sqrt
  have hdim : Tendsto (fun n : ℕ => Real.sqrt (1 / (n + 1 : ℝ))) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  apply squeeze_zero he hbound
  simpa using ((hsqrt.add hr).add hdim).const_mul C

/-- The final two-limit argument: approximants converge at each fixed `m`, and
the transport cost tends to zero uniformly in the matrix dimension. -/
theorem approximation_transfer {e : ℕ → ℝ} {em : ℕ → ℕ → ℝ} {δ : ℕ → ℝ}
    (he : ∀ n, 0 ≤ e n)
    (htriangle : ∀ m n, e n ≤ δ m + em m n)
    (happrox : ∀ m, Tendsto (em m) atTop (nhds 0))
    (htransport : Tendsto δ atTop (nhds 0)) : Tendsto e atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le hb (he n))
  · intro ε hε
    have hd : ∀ᶠ m in atTop, δ m < ε / 2 :=
      (tendsto_order.mp htransport).2 _ (by linarith)
    obtain ⟨m, hm⟩ := hd.exists
    filter_upwards [(tendsto_order.mp (happrox m)).2 (ε / 2) (by linarith)] with n hn
    linarith [htriangle m n]

/-- The triangle estimate in the previous theorem, now for actual expected errors. -/
theorem expected_error_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (u v : Ω → ℝ) (U : ℝ)
    (hu : MeasureTheory.Integrable u μ) (hv : MeasureTheory.Integrable v μ) :
    (∫ ω, |u ω - U| ∂μ) ≤ (∫ ω, |u ω - v ω| ∂μ) + (∫ ω, |v ω - U| ∂μ) := by
  have hbound : ∀ ω, |u ω - U| ≤ |u ω - v ω| + |v ω - U| := by
    intro ω
    simpa only [sub_add_sub_cancel] using abs_add_le (u ω - v ω) (v ω - U)
  have hc : MeasureTheory.Integrable (fun _ : Ω => U) μ := MeasureTheory.integrable_const U
  have huv := (hu.sub hv).abs
  have hvU := (hv.sub hc).abs
  have hi := (hu.sub hc).abs
  calc
    (∫ ω, |u ω - U| ∂μ) ≤ ∫ ω, |u ω - v ω| + |v ω - U| ∂μ :=
      MeasureTheory.integral_mono hi (huv.add hvU) hbound
    _ = _ := MeasureTheory.integral_add huv hvU

/-- The final approximation step in the proof of Theorem 1.2, for actual
expectations and with sample spaces allowed to vary with the dimension.
The transport bound must be uniform in `n`; fixed-`m` convergence alone would
not suffice. -/
theorem expected_potential_convergence_from_approximation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → MeasureTheory.Measure (Ω n)) [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    (u : (n : ℕ) → Ω n → ℝ) (um : (m n : ℕ) → Ω n → ℝ) (U : ℝ)
    (hu : ∀ n, MeasureTheory.Integrable (u n) (μ n))
    (hum : ∀ m n, MeasureTheory.Integrable (um m n) (μ n))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (htransport : ∀ m n, (∫ ω, |u n ω - um m n ω| ∂μ n) ≤ δ m)
    (hfixed : ∀ m, Tendsto (fun n => ∫ ω, |um m n ω - U| ∂μ n) atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, |u n ω - U| ∂μ n) atTop (nhds 0) := by
  apply approximation_transfer
    (em := fun m n => ∫ ω, |um m n ω - U| ∂μ n) (δ := δ)
  · intro n
    exact MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  · intro m n
    exact (expected_error_triangle (μ n) (u n) (um m n) U (hu n) (hum m n)).trans
      (by linarith [htransport m n])
  · exact hfixed
  · exact hδ

end EllipticLaw
