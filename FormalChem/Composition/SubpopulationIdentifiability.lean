module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Identifiability and detection of a resistant subpopulation

A population is a mixture of two subpopulations with different responses to an input.
Write `f` for the fraction carrying the second response. An observation of the mixture
either excludes the single-subpopulation model or is reproduced by some member of it.

## ModelAssumptions

- **Mixture law**. The measured response is the fraction-weighted mean of the two
  subpopulation responses at the same input. Subpopulations do not interact, their
  fractions do not change during the measurement, and the response is read on a scale
  where mixing is linear (for example fractional viability or fractional occupancy).
- **Null family**. The single-subpopulation hypothesis is a family `S : Θ → ℝ → ℝ`
  indexed by unknown parameters. Its pointwise range at an input is the interval the
  hypothesis can produce there. The true sensitive response is assumed to lie in the
  family.
- **Error bounds**. Observation error is bounded in absolute value by `δ ≥ 0`. The bands
  are closed and deterministic; no distributional assumption enters the exclusion results.
- **Variance statements**. `requiredReplicates` and the allocation results read the
  measurement error as a variance and assume independence across replicates, so that the
  mean of `n` replicates has variance `σ ^ 2 / n`. The multiplier `z` is supplied by the
  caller and fixes the confidence convention; it carries no distributional content here.
- **Scope**. Detection concerns the stated input, parameter family and tolerance. A
  mixture inside the enlarged null envelope at every measured input is not evidence of
  absence: `exists_param_matching_mixture` shows some parameter reproduces it exactly.

The separation `gap` between the two subpopulation responses at an input, measured in
units of the tolerance, is what governs detection. The minimum detectable fraction is
the tolerance plus the null slack, divided by the gap.
-/

@[expose] public section

namespace FormalChem.Composition.SubpopulationIdentifiability

open Set

noncomputable section

/-- Response of a two-subpopulation mixture: the fraction-weighted mean of the
sensitive response `rS` and the resistant response `rR` at input `d`. -/
def mixture (f rS rR : ℝ) : ℝ := (1 - f) * rS + f * rR

/-- Separation between the two subpopulation responses at an input. -/
def gap (rS rR : ℝ) : ℝ := rR - rS

/-- The mixture departs from the sensitive response by the fraction times the gap. -/
theorem mixture_sub_sensitive (f rS rR : ℝ) :
    mixture f rS rR - rS = f * gap rS rR := by
  unfold mixture gap; ring

/-- A pure sensitive population is the zero-fraction mixture. -/
@[simp] theorem mixture_zero (rS rR : ℝ) : mixture 0 rS rR = rS := by
  unfold mixture; ring

/-- A pure resistant population is the unit-fraction mixture. -/
@[simp] theorem mixture_one (rS rR : ℝ) : mixture 1 rS rR = rR := by
  unfold mixture; ring

/-- The mixture is monotone in the fraction when the resistant response is the larger. -/
theorem mixture_le_mixture {f f' rS rR : ℝ} (hf : f ≤ f') (hgap : rS ≤ rR) :
    mixture f rS rR ≤ mixture f' rS rR := by
  unfold mixture; nlinarith

/-- The observation `y` differs from the prediction `p` by at most `δ`. -/
def WithinTolerance (δ y p : ℝ) : Prop := |y - p| ≤ δ

/-- Consistency of an observation with the single-subpopulation family: some parameter
predicts it to within the tolerance. -/
def NullConsistent {Θ : Type*} (S : Θ → ℝ) (δ y : ℝ) : Prop :=
  ∃ θ : Θ, WithinTolerance δ y (S θ)

/-- An observation above the null ceiling by more than the tolerance excludes the
single-subpopulation family. -/
theorem not_nullConsistent_of_gt {Θ : Type*} {S : Θ → ℝ} {U δ y : ℝ}
    (hU : ∀ θ, S θ ≤ U) (hy : U + δ < y) : ¬ NullConsistent S δ y := by
  rintro ⟨θ, hθ⟩
  have h := (abs_le.mp hθ).2
  have := hU θ
  linarith

/-- An observation below the null floor by more than the tolerance excludes the
single-subpopulation family. -/
theorem not_nullConsistent_of_lt {Θ : Type*} {S : Θ → ℝ} {L δ y : ℝ}
    (hL : ∀ θ, L ≤ S θ) (hy : y < L - δ) : ¬ NullConsistent S δ y := by
  rintro ⟨θ, hθ⟩
  have h := (abs_le.mp hθ).1
  have := hL θ
  linarith

/-- **Detection from above.** If every single-subpopulation prediction is at most `U`
and the mixture response exceeds `U + δ`, then no observation of the mixture within
tolerance `δ` is consistent with the single-subpopulation family. -/
theorem detection_of_mixture_gt {Θ : Type*} {S : Θ → ℝ} {U δ f rS rR : ℝ}
    (hU : ∀ θ, S θ ≤ U) (hmix : U + δ < mixture f rS rR) :
    ¬ NullConsistent S δ (mixture f rS rR) :=
  not_nullConsistent_of_gt hU hmix

/-- Minimum detectable resistant fraction at an input: the tolerance plus the slack
between the null ceiling and the sensitive response, divided by the gap. -/
def minDetectableFraction (U rS rR δ : ℝ) : ℝ := (U - rS + δ) / gap rS rR

/-- **Detection threshold.** Above the minimum detectable fraction the mixture leaves the
enlarged null envelope, so the single-subpopulation family is excluded. -/
theorem detection_of_fraction_gt {Θ : Type*} {S : Θ → ℝ} {U δ f rS rR : ℝ}
    (hU : ∀ θ, S θ ≤ U) (hgap : 0 < gap rS rR)
    (hf : minDetectableFraction U rS rR δ < f) :
    ¬ NullConsistent S δ (mixture f rS rR) := by
  refine detection_of_mixture_gt hU ?_
  have hlt : U - rS + δ < f * gap rS rR := by
    have := (div_lt_iff₀ hgap).mp hf
    linarith
  have hEq : mixture f rS rR - rS = f * gap rS rR := mixture_sub_sensitive f rS rR
  linarith

/-- With a tight null family at the input (`U = rS`), the threshold is the tolerance
divided by the gap. -/
theorem minDetectableFraction_tight (rS rR δ : ℝ) :
    minDetectableFraction rS rS rR δ = δ / gap rS rR := by
  unfold minDetectableFraction
  have : rS - rS + δ = δ := by ring
  rw [this]

/-- The threshold decreases as the gap widens. -/
theorem minDetectableFraction_antitone {U rS rR rR' δ : ℝ}
    (hnum : 0 ≤ U - rS + δ) (hgap : 0 < gap rS rR) (hle : gap rS rR ≤ gap rS rR') :
    minDetectableFraction U rS rR' δ ≤ minDetectableFraction U rS rR δ := by
  unfold minDetectableFraction at *
  exact div_le_div_of_nonneg_left hnum hgap hle

/-! ### Absence of evidence: when the mixture is reproduced exactly -/

/-- **Non-identifiability.** If the single-subpopulation response sweeps continuously over
a parameter interval and the mixture response lies between the endpoint predictions, then
some parameter reproduces the mixture exactly. No tolerance can exclude the family. -/
theorem exists_param_matching_mixture {a b : ℝ} {S : ℝ → ℝ} {f rS rR : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn S (Icc a b))
    (hm : mixture f rS rR ∈ Icc (S a) (S b)) :
    ∃ θ ∈ Icc a b, S θ = mixture f rS rR :=
  intermediate_value_Icc hab hc hm

/-- A parameter reproducing the mixture makes every observation within tolerance
consistent with the single-subpopulation family: the measurement is uninformative. -/
theorem nullConsistent_of_exact_match {Θ : Type*} {S : Θ → ℝ} {δ y p : ℝ}
    (θ : Θ) (hmatch : S θ = p) (hy : WithinTolerance δ y p) :
    NullConsistent S δ y :=
  ⟨θ, by rw [hmatch]; exact hy⟩

/-- Inside the enlarged null envelope no exclusion is available, because the endpoint
predictions bracket the mixture and the family is continuous in its parameter. -/
theorem no_detection_of_mixture_mem {a b : ℝ} {S : ℝ → ℝ} {δ f rS rR y : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn S (Icc a b))
    (hm : mixture f rS rR ∈ Icc (S a) (S b))
    (hy : WithinTolerance δ y (mixture f rS rR)) :
    NullConsistent (fun θ : Icc a b => S θ.1) δ y := by
  obtain ⟨θ, hθmem, hθ⟩ := exists_param_matching_mixture hab hc hm
  exact ⟨⟨θ, hθmem⟩, by simpa [hθ] using hy⟩

/-! ### Measurement budget and allocation -/

/-- Replicates needed so that the confidence half-width at multiplier `z` fits inside the
detectable margin `f * g`, reading the error as a variance `σ ^ 2` that averages as
`σ ^ 2 / n` over independent replicates. -/
def requiredReplicates (z σ f g : ℝ) : ℝ := (z * σ / (f * g)) ^ 2

/-- **Budget bound.** At or above `requiredReplicates` the scaled variance of the replicate
mean is within the squared detectable margin. -/
theorem variance_le_of_replicates {z σ f g n : ℝ}
    (hn : 0 < n) (hfg : 0 < f * g)
    (hge : requiredReplicates z σ f g ≤ n) :
    z ^ 2 * (σ ^ 2 / n) ≤ (f * g) ^ 2 := by
  unfold requiredReplicates at hge
  have hsq : 0 < (f * g) ^ 2 := by positivity
  have hexp : (z * σ / (f * g)) ^ 2 = z ^ 2 * σ ^ 2 / (f * g) ^ 2 := by
    field_simp [div_pow, mul_pow]
  rw [hexp] at hge
  have h1 : z ^ 2 * σ ^ 2 ≤ n * (f * g) ^ 2 := by
    have := (div_le_iff₀ hsq).mp hge
    linarith
  rw [mul_div_assoc'] at *
  exact (div_le_iff₀ hn).mpr (by linarith [h1])

/-- Information weight of an input: squared gap over variance. Larger is better. -/
def infoWeight (g σ : ℝ) : ℝ := g ^ 2 / σ ^ 2

/-- **Allocation bound.** No distribution of a fixed replicate budget across inputs beats
putting the whole budget at an input of maximal information weight. -/
theorem allocation_le_budget_mul_max {k : ℕ} (w n : Fin k → ℝ) (W : ℝ)
    (hn : ∀ i, 0 ≤ n i) (hW : ∀ i, w i ≤ W) :
    ∑ i, n i * w i ≤ (∑ i, n i) * W := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hW i) (hn i)

/-- The bound is attained by concentrating the budget at a maximal input. -/
theorem allocation_eq_at_max {k : ℕ} (w : Fin k → ℝ) (W N : ℝ) (i₀ : Fin k)
    (hmax : w i₀ = W) :
    (fun i => if i = i₀ then N else 0) i₀ * w i₀ = N * W := by
  simp [hmax]

end

end FormalChem.Composition.SubpopulationIdentifiability
