module

public import FormalChem.ChemicalEngineering.ParallelCSTRMoments

/-!
# Sharp two-moment classification of serial and parallel ideal CSTRs

Independent serial residence times add, so their mean and variance are
the sums of branch means and squared means. Parallel positive normalized
mixtures have the native exponential-mixture law instead.

This is the classical hypoexponential/hyperexponential moment geometry.
Historical reference: T. I. Aliev, ITMO (2013), equations (1), (7), (8),
https://openbooks.itmo.ru/ru/read_article/4127/ (mathematical attribution only).
Danckwerts (1953) supplies the native ideal-reactor residence-time context.

Only the declared independent serial and positive parallel ideal CSTR
classes are compared. No general reactor topology, transient PDE,
measurement-error inference, or experimental model claim is made.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.CSTRSerialParallel

open Finset MeasureTheory ProbabilityTheory Real
open ResidenceTimeDistribution (residenceMeasure cstrDensity cstr_mean cstr_variance
  cstr_normalization)
open ParallelCSTRMoments (momentData mixtureDensity mixture_raw_moment mixture_zeroth_moment)

noncomputable section

/-- Serial mean of an independent sum of ideal CSTR residence times. -/
def serialMean {ι : Type*} [Fintype ι] (τ : ι → ℝ) : ℝ := ∑ i, τ i

/-- Serial variance of an independent sum of ideal CSTR residence times. -/
def serialVariance {ι : Type*} [Fintype ι] (τ : ι → ℝ) : ℝ := ∑ i, τ i ^ 2

private theorem cstr_second {τ : ℝ} (hτ : 0 < τ) :
    (∫ t : ℝ, t ^ 2 ∂residenceMeasure (cstrDensity τ)) = 2 * τ ^ 2 := by
  have h := mixture_raw_moment ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => τ)
    (fun _ _ => zero_le_one) (fun _ _ => hτ) 2
  have hD : mixtureDensity ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => τ) =
      cstrDensity τ := by
    funext t
    simp [mixtureDensity]
  rw [hD] at h
  simpa [momentData, Nat.factorial] using h

private theorem cstr_memLp {τ : ℝ} (hτ : 0 < τ) :
    MemLp (id : ℝ → ℝ) 2 (residenceMeasure (cstrDensity τ)) := by
  apply (memLp_two_iff_integrable_sq (f := (id : ℝ → ℝ))
    measurable_id.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  change (∫ t : ℝ, t ^ 2 ∂residenceMeasure (cstrDensity τ)) ≠ 0
  rw [cstr_second hτ]
  positivity

/-- The serial moment model is the actual independent product of native single-CSTR laws.
This establishes mean and variance of the sum, without claiming a new explicit convolution
density or a transient PDE solution for unequal stages. -/
theorem serial_product_moments {ι : Type*} [Fintype ι] (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) :
    let μ := Measure.pi (fun i => residenceMeasure (cstrDensity (τ i)))
    (∫ ω : ι → ℝ, ∑ i, ω i ∂μ) = serialMean τ ∧
      variance (fun ω : ι → ℝ => ∑ i, ω i) μ = serialVariance τ := by
  let μ (i : ι) := residenceMeasure (cstrDensity (τ i))
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => (cstr_normalization (hτ i)).2
  have hlp (i : ι) : MemLp (id : ℝ → ℝ) 2 (μ i) := cstr_memLp (hτ i)
  have hint (i : ι) : Integrable (fun ω : ι → ℝ => ω i) (Measure.pi μ) :=
    ((hlp i).comp_measurePreserving (measurePreserving_eval μ i)).integrable (by norm_num)
  change (∫ ω : ι → ℝ, ∑ i, ω i ∂Measure.pi μ) = serialMean τ ∧
    variance (fun ω : ι → ℝ => ∑ i, ω i) (Measure.pi μ) = serialVariance τ
  constructor
  · rw [integral_finsetSum univ (fun i _ => hint i), serialMean]
    apply Finset.sum_congr rfl
    intro i _
    have hmap := integral_map (measurePreserving_eval μ i).measurable.aemeasurable
      (f := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
    rw [(measurePreserving_eval μ i).map_eq] at hmap
    exact hmap.symm.trans (cstr_mean (hτ i))
  · calc
      _ = variance (∑ i, fun ω : ι → ℝ => id (ω i)) (Measure.pi μ) := by
        congr 1
        funext ω
        simp [Finset.sum_apply]
      _ = ∑ i, variance (id : ℝ → ℝ) (μ i) := variance_sum_pi (μ := μ) hlp
      _ = _ := by
        unfold serialVariance
        exact Finset.sum_congr rfl (fun i _ => cstr_variance (hτ i))

/-- Exact serial centered-square certificate for d=n+1 stages. -/
theorem serial_centered_identity {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    serialVariance τ - serialMean τ ^ 2 / (n + 1 : ℕ) =
      ∑ i, (τ i - serialMean τ / (n + 1 : ℕ)) ^ 2 := by
  let m := serialMean τ
  let d : ℝ := (n + 1 : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcard : (∑ _ : Fin (n + 1), (m / d) ^ 2) = d * (m / d) ^ 2 := by
    simp [d, nsmul_eq_mul]
  change serialVariance τ - m ^ 2 / d = ∑ i, (τ i - m / d) ^ 2
  calc
    _ = serialVariance τ - 2 * (m / d) * m + d * (m / d) ^ 2 := by
      field_simp
      ring
    _ = (∑ i, τ i ^ 2) - (∑ i, (2 * (m / d)) * τ i) +
        ∑ _ : Fin (n + 1), (m / d) ^ 2 := by
      rw [serialVariance, ← Finset.mul_sum, hcard]
      simp only [m, serialMean]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The exact lower serial variance bound, valid even without sign hypotheses. -/
theorem serial_variance_lower {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    serialMean τ ^ 2 / (n + 1 : ℕ) ≤ serialVariance τ := by
  have h : 0 ≤ ∑ i, (τ i - serialMean τ / (n + 1 : ℕ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith only [serial_centered_identity τ, h]

/-- Lower equality holds exactly for all equal stage mean times. -/
theorem serial_lower_equality {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    serialVariance τ = serialMean τ ^ 2 / (n + 1 : ℕ) ↔
      ∀ i, τ i = serialMean τ / (n + 1 : ℕ) := by
  constructor
  · intro he
    have hs : (∑ i, (τ i - serialMean τ / (n + 1 : ℕ)) ^ 2) = 0 := by
      linarith only [serial_centered_identity τ, he]
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg (τ j - serialMean τ / (n + 1 : ℕ)))).mp hs
    intro i
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (h i (mem_univ _)))
  · intro h
    have hs : (∑ i, (τ i - serialMean τ / (n + 1 : ℕ)) ^ 2) = 0 := by simp [h]
    linarith only [serial_centered_identity τ, hs]

/-- Positive serial stages, at least two, have variance strictly below mean squared. -/
theorem serial_variance_strict_upper {n : ℕ} (hn : 0 < n)
    (τ : Fin (n + 1) → ℝ) (hτ : ∀ i, 0 < τ i) :
    serialVariance τ < serialMean τ ^ 2 := by
  have hlt (i : Fin (n + 1)) : τ i < serialMean τ := by
    have hcard : (univ.erase i : Finset (Fin (n + 1))).card = n := by simp
    have hne : (univ.erase i : Finset (Fin (n + 1))).Nonempty := by
      apply Finset.card_pos.mp
      omega
    have hs : 0 < ∑ j ∈ univ.erase i, τ j := Finset.sum_pos (fun j _ => hτ j) hne
    have he := Finset.sum_erase_add univ τ (mem_univ i)
    unfold serialMean
    linarith only [hs, he]
  unfold serialVariance
  calc
    _ < ∑ i, serialMean τ * τ i := by
      apply Finset.sum_lt_sum
      · intro i _
        simpa only [pow_two] using (mul_lt_mul_of_pos_right (hlt i) (hτ i)).le
      · exact ⟨0, mem_univ _, by simpa only [pow_two] using
          mul_lt_mul_of_pos_right (hlt 0) (hτ 0)⟩
    _ = _ := by rw [← Finset.mul_sum, ← serialMean, pow_two]

/-- Exact one-stage boundary. -/
theorem serial_one_stage (τ : Fin 1 → ℝ) :
    serialVariance τ = serialMean τ ^ 2 := by
  simp [serialVariance, serialMean]

/-- A one-large-stage, other-equal-stage family covering the complete variance interval. -/
def serialShape (n : ℕ) (m x : ℝ) (i : Fin (n + 1)) : ℝ :=
  m / (n + 1 : ℕ) * (if i = 0 then 1 + n * x else 1 - x)

theorem serial_shape_pos (n : ℕ) {m x : ℝ} (hm : 0 < m)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (i : Fin (n + 1)) : 0 < serialShape n m x i := by
  unfold serialShape
  apply mul_pos (by positivity)
  split
  · positivity
  · exact sub_pos.mpr hx1

/-- Exact serial family moments. -/
theorem serial_shape_moments (n : ℕ) (m x : ℝ) :
    serialMean (serialShape n m x) = m ∧
      serialVariance (serialShape n m x) = m ^ 2 * (1 + n * x ^ 2) / (n + 1 : ℕ) := by
  constructor
  · rw [serialMean, Fin.sum_univ_succ]
    simp [serialShape, nsmul_eq_mul]
    field_simp
    ring
  · rw [serialVariance, Fin.sum_univ_succ]
    simp [serialShape, nsmul_eq_mul]
    field_simp
    ring

/-- Exact attainable two-moment range for any prescribed number n+1≥2 of positive stages. -/
theorem serial_attainable_iff {n : ℕ} (hn : 0 < n) {m v : ℝ} (hm : 0 < m) :
    (∃ τ : Fin (n + 1) → ℝ, (∀ i, 0 < τ i) ∧ serialMean τ = m ∧ serialVariance τ = v) ↔
      m ^ 2 / (n + 1 : ℕ) ≤ v ∧ v < m ^ 2 := by
  constructor
  · rintro ⟨τ, hτ, rfl, rfl⟩
    exact ⟨serial_variance_lower τ, serial_variance_strict_upper hn τ hτ⟩
  · rintro ⟨hl, hu⟩
    let d : ℝ := (n + 1 : ℕ)
    have hd : 0 < d := by dsimp [d]; positivity
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let r : ℝ := (d * v - m ^ 2) / ((n : ℝ) * m ^ 2)
    have hden : 0 < (n : ℝ) * m ^ 2 := mul_pos hn' (pow_pos hm 2)
    have h0 : 0 ≤ r := by
      apply div_nonneg _ hden.le
      have h := (div_le_iff₀ hd).mp hl
      linarith only [h]
    have h1 : r < 1 := by
      apply (div_lt_one hden).mpr
      have h := mul_lt_mul_of_pos_left hu hd
      dsimp [d] at h ⊢
      push_cast at h ⊢
      nlinarith only [h]
    let x := sqrt r
    have hx0 : 0 ≤ x := sqrt_nonneg r
    have hxsq : x ^ 2 = r := sq_sqrt h0
    have hx1 : x < 1 := by
      by_contra! h
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
      nlinarith only [hh, hxsq, h1]
    refine ⟨serialShape n m x, serial_shape_pos n hm hx0 hx1,
      (serial_shape_moments n m x).1, ?_⟩
    rw [(serial_shape_moments n m x).2, hxsq]
    dsimp [r, d]
    field_simp
    ring

/-- A two-moment observation gives a necessary lower bound on the serial stage count. -/
theorem serial_stage_count_lower {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : ∀ i, 0 < τ i) :
    serialMean τ ^ 2 / serialVariance τ ≤ (n + 1 : ℕ) := by
  have hv : 0 < serialVariance τ := Finset.sum_pos (fun j _ => pow_pos (hτ j) 2)
    ⟨0, mem_univ _⟩
  have hd : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hv).mpr
  have h := (div_le_iff₀ hd).mp (serial_variance_lower τ)
  linarith only [h]

/-- Parallel mean with branch probabilities. -/
def parallelMean {ι : Type*} (S : Finset ι) (w τ : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * τ i

/-- Parallel variance from the native exponential branch second moments. -/
def parallelVariance {ι : Type*} (S : Finset ι) (w τ : ι → ℝ) : ℝ :=
  2 * (∑ i ∈ S, w i * τ i ^ 2) - parallelMean S w τ ^ 2

/-- The exact surplus over a single-stage variance is twice the mixing variance. -/
theorem parallel_centered_identity {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hs : ∑ i ∈ S, w i = 1) :
    parallelVariance S w τ - parallelMean S w τ ^ 2 =
      2 * (∑ i ∈ S, w i * (τ i - parallelMean S w τ) ^ 2) := by
  let m := parallelMean S w τ
  have hsum : (∑ i ∈ S, w i * (τ i - m) ^ 2) =
      (∑ i ∈ S, w i * τ i ^ 2) - 2 * m * m + m ^ 2 := by
    calc
      _ = ∑ i ∈ S, ((w i * τ i ^ 2 - (2 * m) * (w i * τ i)) + m ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hs, mul_one]
        simp only [m, parallelMean]
  change 2 * (∑ i ∈ S, w i * τ i ^ 2) - m ^ 2 - m ^ 2 = _
  rw [hsum]
  ring

/-- Nonnegative unit-total mixing weights force variance at least mean squared. -/
theorem parallel_variance_lower {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1) :
    parallelMean S w τ ^ 2 ≤ parallelVariance S w τ := by
  have h : 0 ≤ ∑ i ∈ S, w i * (τ i - parallelMean S w τ) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  linarith only [parallel_centered_identity S w τ hs, h]

/-- Equality characterizes the positive-mass branches, not unobserved zero-weight branches. -/
theorem parallel_equality_iff {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1) :
    parallelVariance S w τ = parallelMean S w τ ^ 2 ↔
      ∀ i ∈ S, 0 < w i → τ i = parallelMean S w τ := by
  constructor
  · intro h i hi hwi
    have hz : (∑ j ∈ S, w j * (τ j - parallelMean S w τ) ^ 2) = 0 := by
      linarith only [parallel_centered_identity S w τ hs, h]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (hw j hj) (sq_nonneg _))).mp hz i hi
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz').resolve_left hwi.ne'))
  · intro h
    have hz : (∑ j ∈ S, w j * (τ j - parallelMean S w τ) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hw0 : w j = 0
      · simp [hw0]
      · rw [h j hj (lt_of_le_of_ne (hw j hj) (Ne.symm hw0))]
        simp
    linarith only [parallel_centered_identity S w τ hs, hz]

/-- Positive branch means and nonnegative unit-total weights imply a positive mean. -/
theorem parallel_mean_pos {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hτ : ∀ i ∈ S, 0 < τ i) (hs : ∑ i ∈ S, w i = 1) :
    0 < parallelMean S w τ := by
  have he : ∃ i ∈ S, 0 < w i := by
    by_contra! h
    have hzero : (∑ i ∈ S, w i) = 0 := Finset.sum_eq_zero
      (fun i hi => le_antisymm (h i hi) (hw i hi))
    linarith only [hzero, hs]
  obtain ⟨i, hi, hwi⟩ := he
  exact Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj) (hτ j hj).le)
    ⟨i, hi, mul_pos hwi (hτ i hi)⟩

/-- Actual mean and variance of the native positive parallel CSTR residence law. -/
theorem parallel_measure_moments {ι : Type*} (S : Finset ι) (w τ : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hτ : ∀ i ∈ S, 0 < τ i) (hs : ∑ i ∈ S, w i = 1) :
    let μ := residenceMeasure (mixtureDensity S w τ)
    IsProbabilityMeasure μ ∧ (∫ t : ℝ, t ∂μ) = parallelMean S w τ ∧
      variance id μ = parallelVariance S w τ := by
  let μ := residenceMeasure (mixtureDensity S w τ)
  have hz := mixture_zeroth_moment S w τ hw hτ hs
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.mpr
    (by simpa [μ, integral_const] using hz)
  let _ : IsProbabilityMeasure μ := hprob
  have hmean : (∫ t : ℝ, t ∂μ) = parallelMean S w τ := by
    simpa [μ, momentData, parallelMean] using mixture_raw_moment S w τ hw hτ 1
  have hsecond : (∫ t : ℝ, t ^ 2 ∂μ) = 2 * (∑ i ∈ S, w i * τ i ^ 2) := by
    simpa [μ, momentData, Nat.factorial] using mixture_raw_moment S w τ hw hτ 2
  have hmpos := parallel_mean_pos S w τ hw hτ hs
  have hv := parallel_variance_lower S w τ hw hs
  have hsecondpos : 0 < 2 * (∑ i ∈ S, w i * τ i ^ 2) := by
    unfold parallelVariance at hv
    nlinarith only [hv, pow_pos hmpos 2]
  have hi : Integrable (fun t : ℝ => t ^ 2) μ :=
    Integrable.of_integral_ne_zero (hsecond.trans_gt hsecondpos).ne'
  have hLp := (memLp_two_iff_integrable_sq (f := (id : ℝ → ℝ))
    measurable_id.aestronglyMeasurable).mpr hi
  refine ⟨hprob, hmean, ?_⟩
  rw [variance_eq_sub hLp]
  change (∫ t : ℝ, t ^ 2 ∂μ) - (∫ t : ℝ, t ∂μ) ^ 2 = _
  rw [hsecond, hmean, parallelVariance]

/-- Two positive means bracketing the target, with the exact interpolating probabilities. -/
def twoBranchMeans (a b : ℝ) : Fin 2 → ℝ := ![a, b]
/-- Barycentric mixture weights on two branch means. -/
def twoBranchWeights (a m b : ℝ) : Fin 2 → ℝ := ![(b - m) / (b - a), (m - a) / (b - a)]

theorem two_branch_moments {a m b : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m < b) :
    (∀ i, 0 < twoBranchMeans a b i) ∧ (∀ i, 0 < twoBranchWeights a m b i) ∧
      (∑ i, twoBranchWeights a m b i) = 1 ∧
      parallelMean univ (twoBranchWeights a m b) (twoBranchMeans a b) = m ∧
      parallelVariance univ (twoBranchWeights a m b) (twoBranchMeans a b) =
        2 * (m * (a + b) - a * b) - m ^ 2 := by
  have hd : 0 < b - a := sub_pos.mpr (ham.trans hmb)
  have hbp : 0 < b := ha.trans (ham.trans hmb)
  have hmean : parallelMean univ (twoBranchWeights a m b) (twoBranchMeans a b) = m := by
    simp [parallelMean, twoBranchWeights, twoBranchMeans, Fin.sum_univ_two]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hmean, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hbp
  · intro i
    fin_cases i
    · exact div_pos (sub_pos.mpr hmb) hd
    · exact div_pos (sub_pos.mpr ham) hd
  · simp [twoBranchWeights, Fin.sum_univ_two]
    field_simp
    ring
  · rw [parallelVariance, hmean]
    simp [twoBranchWeights, twoBranchMeans, Fin.sum_univ_two]
    field_simp
    ring

/-- Every strictly super-unit CV squared is attained by two distinct positive
branch means and strictly positive probabilities. -/
theorem parallel_above_attainable {m v : ℝ} (hm : 0 < m) (hv : m ^ 2 < v) :
    ∃ τ w : Fin 2 → ℝ, Function.Injective τ ∧ (∀ i, 0 < τ i) ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i) = 1 ∧ parallelMean univ w τ = m ∧ parallelVariance univ w τ = v := by
  let a := m / 2
  let b := v / m
  have ha : 0 < a := by positivity
  have ham : a < m := by dsimp [a]; linarith
  have hmb : m < b := (lt_div_iff₀ hm).mpr (by simpa [pow_two] using hv)
  obtain ⟨ht, hw, hs, hmean, hvar⟩ := two_branch_moments ha ham hmb
  refine ⟨twoBranchMeans a b, twoBranchWeights a m b, ?_, ht, hw, hs, hmean, ?_⟩
  · intro i j h
    have hne : a ≠ b := ne_of_lt (ham.trans hmb)
    fin_cases i <;> fin_cases j <;> simp_all [twoBranchMeans]
  · rw [hvar]
    dsimp [a, b]
    field_simp
    ring

/-- Unit CV squared is attained by a single effective stage at the observed mean. -/
theorem parallel_single_attains {m : ℝ} :
    parallelMean ({()} : Finset Unit) (fun _ => 1) (fun _ => m) = m ∧
      parallelVariance ({()} : Finset Unit) (fun _ => 1) (fun _ => m) = m ^ 2 := by
  simp [parallelMean, parallelVariance]
  ring


/-- Every variance strictly between zero and the single-CSTR variance is
realizable by a finite independent serial family with at least two stages. -/
theorem below_unit_serial_realizable {m v : ℝ} (hm : 0 < m) (hv : 0 < v) (hlt : v < m ^ 2) :
    ∃ n : ℕ, 0 < n ∧ ∃ τ : Fin (n + 1) → ℝ,
      (∀ i, 0 < τ i) ∧ serialMean τ = m ∧ serialVariance τ = v := by
  obtain ⟨k, hk⟩ := exists_nat_ge (m ^ 2 / v)
  have hn : 0 < k + 1 := by omega
  refine ⟨k + 1, hn, (serial_attainable_iff hn hm).mpr ⟨?_, hlt⟩⟩
  apply (div_le_iff₀ (by positivity : 0 < ((k + 1 + 1 : ℕ) : ℝ))).mpr
  have h := (div_le_iff₀ hv).mp hk
  push_cast
  nlinarith only [h, hv]

/-- Full parallel attainable interval, allowing an inactive branch to express
the single effective CSTR at its lower endpoint. Strictly above the endpoint,
two distinct branches with positive weights suffice. -/
theorem parallel_attainable_iff {m v : ℝ} (hm : 0 < m) :
    (∃ τ w : Fin 2 → ℝ, (∀ i, 0 < τ i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      parallelMean univ w τ = m ∧ parallelVariance univ w τ = v) ↔ m ^ 2 ≤ v := by
  constructor
  · rintro ⟨τ, w, _, hw, hs, rfl, rfl⟩
    exact parallel_variance_lower univ w τ (fun i _ => hw i) hs
  · intro hv
    rcases eq_or_lt_of_le hv with he | hlt
    · subst v
      refine ⟨fun _ => m, ![1, 0], fun _ => hm, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two]
      · norm_num [parallelMean, Fin.sum_univ_two]
      · simp [parallelVariance, parallelMean, Fin.sum_univ_two]
        ring
    · obtain ⟨τ, w, _, ht, hw, hs, hμ, hvar⟩ := parallel_above_attainable hm hlt
      exact ⟨τ, w, ht, fun i => (hw i).le, hs, hμ, hvar⟩

/-- At a common measured mean, an actual positive multi-stage serial model
always has strictly smaller variance than every admissible positive parallel mixture. -/
theorem serial_parallel_separated {n : ℕ} (hn : 0 < n) {ι : Type*} (S : Finset ι)
    (τs : Fin (n + 1) → ℝ) (w τp : ι → ℝ) (ht : ∀ i, 0 < τs i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hm : serialMean τs = parallelMean S w τp) :
    serialVariance τs < parallelVariance S w τp := by
  have h := serial_variance_strict_upper hn τs ht
  rw [hm] at h
  exact h.trans_le (parallel_variance_lower S w τp hw hs)

/-- A zero-mass branch may have a different mean even at exact unit CV squared. -/
theorem zero_weight_control :
    parallelMean univ (![1, 0] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℝ) = 1 ∧
      parallelVariance univ (![1, 0] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℝ) = 1 := by
  norm_num [parallelMean, parallelVariance, Fin.sum_univ_two]

/-- Signed weights invalidate the parallel lower bound, even with positive resulting variance. -/
theorem signed_weight_control :
    (∑ i, (![2, -1] : Fin 2 → ℝ) i) = 1 ∧
      parallelMean univ (![2, -1] : Fin 2 → ℝ) (![1, 11 / 10] : Fin 2 → ℝ) = 9 / 10 ∧
      parallelVariance univ (![2, -1] : Fin 2 → ℝ) (![1, 11 / 10] : Fin 2 → ℝ) = 77 / 100 := by
  norm_num [parallelMean, parallelVariance, Fin.sum_univ_two]

end

end FormalChem.ChemicalEngineering.CSTRSerialParallel
