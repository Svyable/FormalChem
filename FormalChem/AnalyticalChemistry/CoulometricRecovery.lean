module

public import FormalChem.AnalyticalChemistry.CoulometricAnalysis

/-!
# Separating analyte and background charge by finite differences

Three equally spaced cumulative charge readings determine the exhaustive analyte charge,
the one-step survival factor and the background charge per step. The initial charge is zero
by integration. Two readings may coincide even when the exhaustive charges are different.
A fourth reading tests whether all components of a positive finite mixture have one rate.

The forward model is the potentiostatic current of `CoulometricAnalysis` (Bard and Faulkner,
*Electrochemical Methods*, 2nd ed., Ch. 1). The inverse and the mixture test below are
algebraic consequences of that model.

## Physical Scope

* `SamplingAssumptions` requires positive initial analyte current in A, decay rate in inverse
  seconds and spacing in seconds. The time origin and spacing are known. The product of rate
  and spacing is dimensionless. The background current is constant and may have either sign.
* The single-component inverse assumes first-order decay throughout the run. Exhaustive charge
  in C refers to the analyte contribution alone. The background term grows linearly with time.
* In the mixture test the integrated charges of finitely many independent, positive components
  add. Equal rates can hide multiple components. A common rate does not establish chemical purity.
* Zero spacing or zero initial current destroys the curvature signal. Signed components may
  cancel. Drift or measurement error can invalidate the test. No noise tolerance is asserted.
* Second differences cancel any linear background independently of its sign. The witness
  `sampling_witness` supplies positive parameters and `two_readings_ambiguous` exhibits two runs.
-/

@[expose] public noncomputable section

namespace FormalChem.AnalyticalChemistry.CoulometricRecovery

open FormalChem.AnalyticalChemistry.CoulometricAnalysis

/-- Physical conditions on one exponential and its sampling clock. -/
structure SamplingAssumptions (initial rate h : ℝ) : Prop where
  initial_pos : 0 < initial
  rate_pos : 0 < rate
  spacing_pos : 0 < h

/-- A one-ampere initial signal with unit rate sampled every second. -/
theorem sampling_witness : SamplingAssumptions 1 1 1 :=
  ⟨one_pos, one_pos, one_pos⟩

/-- Integrated charge at the end of step `n` in a run with constant background current `B`. -/
def sample (initial rate B h : ℝ) (n : ℕ) : ℝ :=
  charge (fun t ↦ potentiostaticCurrent initial rate t + B) (n * h)

/-- The decrease in charge delivered in successive sampling intervals. -/
def curvature (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * q (n + 1) - q n - q (n + 2)

variable {I k h : ℝ}

/-- The signed background contributes its current times elapsed time. -/
theorem sample_eq (hk : 0 < k) (I B h : ℝ) (n : ℕ) :
    sample I k B h n = I / k * (1 - Real.exp (-k * h) ^ n) + B * (n * h) := by
  have hc : Continuous (potentiostaticCurrent I k) := by
    unfold potentiostaticCurrent
    fun_prop
  unfold sample
  rw [charge_add (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    potentiostatic_charge I _ hk, charge_constant, show -k * (n * h) = n * (-k * h) by ring,
    Real.exp_natCast_mul]

/-- Differencing removes the background exactly, leaving a geometric sequence. -/
theorem curvature_eq (hk : 0 < k) (I B h : ℝ) (n : ℕ) :
    curvature (sample I k B h) n =
      I / k * (1 - Real.exp (-k * h)) ^ 2 * Real.exp (-k * h) ^ n := by
  simp only [curvature, sample_eq hk, pow_add, pow_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private theorem curvature_mass_pos (hs : SamplingAssumptions I k h) :
    0 < I / k * (1 - Real.exp (-k * h)) ^ 2 := by
  have hr : Real.exp (-k * h) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs.rate_pos) hs.spacing_pos)
  exact mul_pos (div_pos hs.initial_pos hs.rate_pos) (pow_pos (sub_pos.mpr hr) _)

/-- Three finite readings give the survival factor, exhaustive analyte charge and background
charge per step. Both denominators are strictly positive under the sampling assumptions. -/
theorem three_readings (hs : SamplingAssumptions I k h) (B : ℝ) :
    let q := sample I k B h
    let D := curvature q 0
    let E := curvature q 1
    0 < E ∧ E < D ∧ E / D = Real.exp (-k * h) ∧
      D ^ 3 / (D - E) ^ 2 = I / k ∧ q 1 - D ^ 2 / (D - E) = B * h := by
  dsimp only
  rw [curvature_eq hs.rate_pos, curvature_eq hs.rate_pos, sample_eq hs.rate_pos,
    pow_zero, mul_one, pow_one, Nat.cast_one, one_mul]
  have hd := curvature_mass_pos hs
  have hr : Real.exp (-k * h) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs.rate_pos) hs.spacing_pos)
  have he := mul_lt_of_lt_one_right hd hr
  refine ⟨mul_pos hd (Real.exp_pos _), he, ?_, ?_, ?_⟩
  · rw [div_eq_iff hd.ne']
    ring
  · rw [div_eq_iff (pow_ne_zero 2 (sub_pos.mpr he).ne')]
    ring
  · rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
    rw [eq_div_iff (sub_pos.mpr he).ne']
    ring

/-- At unit spacing two positive runs give the same 4 C and 7 C readings, although their
exhaustive charges are 4 C and 9 C. -/
theorem two_readings_ambiguous :
    ∃ I₁ k₁ B₁ I₂ k₂ B₂ : ℝ,
      SamplingAssumptions I₁ k₁ 1 ∧ SamplingAssumptions I₂ k₂ 1 ∧
      0 < B₁ ∧ 0 < B₂ ∧ I₁ / k₁ = 4 ∧ I₂ / k₂ = 9 ∧
      sample I₁ k₁ B₁ 1 1 = 4 ∧ sample I₂ k₂ B₂ 1 1 = 4 ∧
      sample I₁ k₁ B₁ 1 2 = 7 ∧ sample I₂ k₂ B₂ 1 2 = 7 := by
  have h₁ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  refine ⟨4 * Real.log 2, Real.log 2, 2, 9 * Real.log (3 / 2), Real.log (3 / 2), 1,
    ⟨by positivity, h₁, one_pos⟩, ⟨by positivity, h₂, one_pos⟩, ?_⟩
  norm_num [sample_eq h₁, sample_eq h₂, Real.exp_neg, Real.exp_log, h₁.ne', h₂.ne']

variable {ι : Type*}

/-- Cumulative charge from a finite family of analytes and one common background. -/
def mixture (s : Finset ι) (initial rate : ι → ℝ) (B h : ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ s, sample (initial i) (rate i) 0 h n) + B * (n * h)

private theorem mixture_curvature (s : Finset ι) (initial rate : ι → ℝ) (B h : ℝ)
    (hs : ∀ i ∈ s, SamplingAssumptions (initial i) (rate i) h) (n : ℕ) :
    curvature (mixture s initial rate B h) n =
      ∑ i ∈ s, initial i / rate i * (1 - Real.exp (-rate i * h)) ^ 2 *
        Real.exp (-rate i * h) ^ n := by
  have he : (∑ i ∈ s, curvature (sample (initial i) (rate i) 0 h) n) =
      ∑ i ∈ s, initial i / rate i * (1 - Real.exp (-rate i * h)) ^ 2 *
        Real.exp (-rate i * h) ^ n :=
    Finset.sum_congr rfl fun i hi ↦ curvature_eq (hs i hi).rate_pos _ _ _ _
  rw [← he]
  simp only [curvature, mixture, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem squares (s : Finset ι) (w r : ι → ℝ) (D E : ℝ) :
    (∑ i ∈ s, w i * (D * r i - E) ^ 2) =
      D ^ 2 * (∑ i ∈ s, w i * r i ^ 2) - 2 * D * E * (∑ i ∈ s, w i * r i) +
        E ^ 2 * (∑ i ∈ s, w i) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Four readings test for distinct rates. The determinant is always nonnegative and
vanishes exactly when all positive components have the same rate. -/
theorem four_readings (s : Finset ι) (hne : s.Nonempty) (initial rate : ι → ℝ) (B h : ℝ)
    (hs : ∀ i ∈ s, SamplingAssumptions (initial i) (rate i) h) :
    let q := mixture s initial rate B h
    let D := curvature q 0
    let E := curvature q 1
    let F := curvature q 2
    E ^ 2 ≤ D * F ∧ (D * F = E ^ 2 ↔ ∃ k, ∀ i ∈ s, rate i = k) := by
  let r (i : ι) := Real.exp (-rate i * h)
  let w (i : ι) := initial i / rate i * (1 - r i) ^ 2
  let D := ∑ i ∈ s, w i
  let E := ∑ i ∈ s, w i * r i
  let F := ∑ i ∈ s, w i * r i ^ 2
  dsimp only
  simp only [mixture_curvature s initial rate B h hs, pow_zero, mul_one, pow_one]
  change E ^ 2 ≤ D * F ∧ (D * F = E ^ 2 ↔ ∃ k, ∀ i ∈ s, rate i = k)
  have hw (i) (hi : i ∈ s) : 0 < w i := curvature_mass_pos (hs i hi)
  have hd : 0 < D := Finset.sum_pos hw hne
  have hsq : (∑ i ∈ s, w i * (D * r i - E) ^ 2) = D * (D * F - E ^ 2) := by
    rw [squares]
    change D ^ 2 * F - 2 * D * E * E + E ^ 2 * D = _
    ring
  have hn (i) (hi : i ∈ s) : 0 ≤ w i * (D * r i - E) ^ 2 :=
    mul_nonneg (hw i hi).le (sq_nonneg _)
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hd
    rw [← hsq]
    exact Finset.sum_nonneg hn
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hsq
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsq
    have hr (i) (hi : i ∈ s) : D * r i = E :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hz i hi)).resolve_left (hw i hi).ne'))
    obtain ⟨j, hj⟩ := hne
    refine ⟨rate j, fun i hi ↦ ?_⟩
    have hij : r i = r j := mul_left_cancel₀ hd.ne' ((hr i hi).trans (hr j hj).symm)
    exact neg_injective (mul_right_cancel₀ (hs j hj).spacing_pos.ne' (Real.exp_injective hij))
  · rintro ⟨k, hk⟩
    have he : E = D * Real.exp (-k * h) := by
      unfold E D
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [r, hk i hi]
    have hf : F = D * Real.exp (-k * h) ^ 2 := by
      unfold F D
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [r, hk i hi]
    rw [he, hf]
    ring

end FormalChem.AnalyticalChemistry.CoulometricRecovery
