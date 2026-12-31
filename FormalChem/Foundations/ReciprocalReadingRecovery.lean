module

public import FormalChem.Foundations.BoundedErrorRecovery
public import FormalChem.Foundations.IntervalReadingRecovery
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The intercept of a reciprocal law with errors in every setting

A reading at true setting `t > 0` is `s + n * log t - b / t`, to within `ε`. The power `n ≥ 0` is
known, the slope `b ≥ 0` and the intercept `s` are not, and `s` is wanted. The true setting of each
run is within `δ` of its nominal value `T > δ`, independently from run to run.

* `settingError_eq`: the possible records are exactly the interval readings with ends taken at
  `T - δ` and `T + δ`. Neither `1 / t` nor `log t` is linearized.
* `isLeast_exactDesignError`: with exact settings in `[T₁, T₂]` the least worst-case error over all
  finite designs and all estimators is `ε * ((T₂ + T₁) / (T₂ - T₁))`. This is an instance of
  `BoundedErrorRecovery.isLeast_boxDesignError` in the coordinate `1 / T`, not a new result.
* `settingError_eq_empty`: with `δ > 0` and no cap on the slope, no finite design guarantees any
  finite error.
* `exists_isLeast_settingDesignError`: with the slope in `[α, β]`, the exact least error is attained
  by the hottest setting and one colder one, the one with the largest `coldFloor`.
* `extremes_best_iff`: the two ends of the window are best for every slope cap exactly when
  `(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2`. On a wider window an interior setting beats the cold end
  once the cap is large enough (`exists_interior_better`).

## Provenance
The lower bounds use the two-point argument of optimal recovery (Smolyak; Micchelli and Rivlin).
That errors in the settings can rule out every finite guarantee is classical in statistics (Gleser
and Hwang 1987). The logarithm is handled with Bernoulli's inequality.

## Physical Scope
- Settings are positive real numbers and every true setting is positive because `δ < T`.
- Errors are deterministic bounds; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.ReciprocalReadingRecovery

open FormalChem.Foundations.IntervalReadingRecovery
open Real

noncomputable section

variable {ι : Type*} {n δ ε α β T T₁ T₂ : ℝ} {K : Set ℝ} {x : ι → ℝ}

/-- The reading at setting `t` for intercept `s` and slope `b`, with a known power `n`. -/
def reciprocalLaw (n s b t : ℝ) : ℝ := s + n * log t - b / t

/-- The state `θ = (s, b)` has its slope in `K` and can produce the record `z` when each true
setting is within `δ` of its nominal value and each reading is within `ε`. -/
def SettingReading (n δ ε : ℝ) (K : Set ℝ) (x : ι → ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  θ.2 ∈ K ∧ ∀ i, ∃ t, |t - x i| ≤ δ ∧ |z i - reciprocalLaw n θ.1 θ.2 t| ≤ ε

/-- The errors that some estimator guarantees for the intercept from the nominal settings `x`. -/
def settingError (n δ ε : ℝ) (K : Set ℝ) (x : ι → ℝ) : Set ℝ :=
  recoveryError (SettingReading n δ ε K x) Prod.fst

/-- The law increases with the setting when the slope and the power are nonnegative. -/
theorem reciprocalLaw_mono (hn : 0 ≤ n) {s b t t' : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (h : t ≤ t') :
    reciprocalLaw n s b t ≤ reciprocalLaw n s b t' := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log ht h) hn
  have h₂ := div_le_div_of_nonneg_left hb ht h
  simp only [reciprocalLaw]
  linarith

/-- The readings possible at a nominal setting `T` form exactly one closed interval. -/
theorem exists_setting_iff (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hT : δ < T) {s b z : ℝ}
    (hb : 0 ≤ b) : (∃ t, |t - T| ≤ δ ∧ |z - reciprocalLaw n s b t| ≤ ε) ↔
      reciprocalLaw n s b (T - δ) - ε ≤ z ∧ z ≤ reciprocalLaw n s b (T + δ) + ε := by
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    obtain ⟨h₃, h₄⟩ := abs_le.1 hz
    have h₅ := reciprocalLaw_mono (s := s) hn hb (sub_pos.2 hT) (show T - δ ≤ t by linarith)
    have h₆ := reciprocalLaw_mono (s := s) hn hb (show 0 < t by linarith)
      (show t ≤ T + δ by linarith)
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    have hle : T - δ ≤ T + δ := by linarith
    have hc : ContinuousOn (reciprocalLaw n s b) (Set.Icc (T - δ) (T + δ)) := by
      have h0 : ∀ t ∈ Set.Icc (T - δ) (T + δ), t ≠ 0 := fun t ht => by linarith [ht.1]
      unfold reciprocalLaw
      exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.log h0))).sub
        (continuousOn_const.div continuousOn_id h0)
    have hm := reciprocalLaw_mono (s := s) hn hb (sub_pos.2 hT) hle
    obtain ⟨t, ht, hy⟩ := intermediate_value_Icc hle hc
      (show max (reciprocalLaw n s b (T - δ)) (min z (reciprocalLaw n s b (T + δ))) ∈
        Set.Icc (reciprocalLaw n s b (T - δ)) (reciprocalLaw n s b (T + δ)) from
        ⟨le_max_left _ _, max_le hm (min_le_right _ _)⟩)
    refine ⟨t, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [hy, abs_le]
    rcases le_total z (reciprocalLaw n s b (T + δ)) with h | h
    · rw [min_eq_left h]
      rcases le_total z (reciprocalLaw n s b (T - δ)) with h' | h'
      · rw [max_eq_left h']; constructor <;> linarith
      · rw [max_eq_right h']; constructor <;> linarith
    · rw [min_eq_right h, max_eq_right hm]
      constructor <;> linarith

/-- **Exact reduction to intervals.** Uncertain settings in the reciprocal law are the same as
interval readings with ends at `T - δ` and `T + δ`. -/
theorem settingError_eq (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hK : ∀ b ∈ K, 0 ≤ b)
    (hx : ∀ i, δ < x i) :
    settingError n δ ε K x = intervalError (fun T => n * log (T - δ) - ε)
      (fun T => n * log (T + δ) + ε) (fun T => (T - δ)⁻¹) (fun T => (T + δ)⁻¹) K x := by
  have : SettingReading n δ ε K x = IntervalReading (fun T => n * log (T - δ) - ε)
      (fun T => n * log (T + δ) + ε) (fun T => (T - δ)⁻¹) (fun T => (T + δ)⁻¹) K x := by
    funext θ z
    refine propext (and_congr_right fun hb => forall_congr' fun i => ?_)
    rw [exists_setting_iff hn hδ hε (hx i) (hK _ hb)]
    simp only [reciprocalLaw, div_eq_mul_inv]
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> linarith
  rw [settingError, intervalError, this]

/-- **No finite guarantee without a slope cap.** With independent setting errors and unlimited
slopes, no finite set of runs and no estimator guarantee any finite error for the intercept, even
with exact readings. -/
theorem settingError_eq_empty [Finite ι] (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hK : ∀ b ∈ K, 0 ≤ b) (hK' : ¬BddAbove K) (hx : ∀ i, δ < x i) :
    settingError n δ ε K x = ∅ := by
  rw [settingError_eq hn hδ.le hε hK hx]
  obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove
  have hM' : ∀ i, x i ≤ max M δ := fun i => (hM ⟨i, rfl⟩).trans (le_max_left _ _)
  have hpos : 0 < max M δ + δ := by linarith [le_max_right M δ]
  refine intervalError_eq_empty hK hK' (fun i => ?_) (g := 2 * δ / (max M δ + δ) ^ 2)
    (by positivity) fun i => ?_
  · have := mul_le_mul_of_nonneg_left
      (log_le_log (sub_pos.2 (hx i)) (show x i - δ ≤ x i + δ by linarith)) hn
    linarith
  · have h₁ : 0 < x i - δ := sub_pos.2 (hx i)
    have h₂ : 0 < x i + δ := by linarith
    have : (x i - δ)⁻¹ - (x i + δ)⁻¹ = 2 * δ / ((x i - δ) * (x i + δ)) := by field_simp; ring
    have h₃ : 2 * δ / (max M δ + δ) ^ 2 ≤ 2 * δ / ((x i - δ) * (x i + δ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [sq]
      exact mul_le_mul (by linarith [hM' i]) (by linarith [hM' i]) h₂.le hpos.le
    linarith

/-- The spread of `log t` over the true settings allowed at the nominal setting `T`. -/
def logSpread (δ T : ℝ) : ℝ := log ((T + δ) / (T - δ))

/-- The least slope still compatible, in the worst case, with a cold run at `T` beside a hot run
at `T₂` when the slope may be as large as `β`. -/
def coldFloor (n δ ε β T₂ T : ℝ) : ℝ :=
  (β * ((T + δ)⁻¹ - (T₂ - δ)⁻¹) - 4 * ε - n * logSpread δ T - n * logSpread δ T₂) /
    ((T - δ)⁻¹ - (T₂ + δ)⁻¹)

/-- The least worst-case intercept error when the hot run is at `T₂`, the slope cap is `β` and the
colder runs exclude slopes below `b`. -/
def hotRadius (n δ ε β T₂ b : ℝ) : ℝ :=
  ε + (n * logSpread δ T₂ + β / (T₂ - δ) - b / (T₂ + δ)) / 2

theorem logSpread_eq (hδ : 0 ≤ δ) (hT : δ < T) : logSpread δ T = log (T + δ) - log (T - δ) :=
  log_div (by linarith) (by linarith)

theorem logSpread_nonneg (hδ : 0 ≤ δ) (hT : δ < T) : 0 ≤ logSpread δ T :=
  log_nonneg ((one_le_div (by linarith)).2 (by linarith))

/-- Bernoulli's inequality for the spread: `(T - δ) * logSpread δ T` increases with `T`. -/
theorem mul_logSpread_le (hδ : 0 ≤ δ) (hT₁ : δ < T₁) (h : T₁ ≤ T) :
    (T₁ - δ) * logSpread δ T₁ ≤ (T - δ) * logSpread δ T := by
  have h₁ : 0 < T₁ - δ := by linarith
  have h₂ : 0 < T - δ := by linarith
  have e : ∀ {y : ℝ}, 0 < y - δ → (y + δ) / (y - δ) = 1 + 2 * δ / (y - δ) := fun hy => by
    field_simp; ring
  have hp : 0 < 1 + 2 * δ / (T₁ - δ) := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := 2 * δ / (T₁ - δ)) (by linarith)
    (p := (T₁ - δ) / (T - δ)) (by positivity) ((div_le_one h₂).2 (by linarith))
  have hs : 1 + (T₁ - δ) / (T - δ) * (2 * δ / (T₁ - δ)) = 1 + 2 * δ / (T - δ) := by field_simp
  rw [hs] at hb
  have hl := log_le_log (rpow_pos_of_pos hp _) hb
  rw [log_rpow hp, div_mul_eq_mul_div, div_le_iff₀ h₂] at hl
  rw [logSpread, logSpread, e h₁, e h₂]
  linarith

/-- The spread decreases with the setting. -/
theorem logSpread_anti (hδ : 0 ≤ δ) (hT₁ : δ < T₁) (h : T₁ ≤ T) :
    logSpread δ T ≤ logSpread δ T₁ := by
  have h₁ : 0 < T₁ - δ := by linarith
  refine log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) h₁]
  nlinarith

/-- The hottest setting is the best single one. -/
theorem isAnchor_hot (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (h : T₁ ≤ T₂) :
    IsAnchor (fun T => n * log (T - δ) - ε) (fun T => n * log (T + δ) + ε)
      (fun T => (T - δ)⁻¹) (fun T => (T + δ)⁻¹) (Set.Icc T₁ T₂) T₂ := by
  have h₂ : 0 < T₂ - δ := by linarith
  have w : ∀ {y : ℝ}, δ < y → (y - δ)⁻¹ - (y + δ)⁻¹ = 2 * δ / ((y - δ) * (y + δ)) := by
    intro y hy
    have : y - δ ≠ 0 := by linarith
    have : y + δ ≠ 0 := by linarith
    field_simp; ring
  refine ⟨⟨h, le_rfl⟩, (inv_pos.2 (by linarith)).le, inv_strictAnti₀ h₂ (by linarith), ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have := mul_nonneg hn (logSpread_nonneg hδ.le (show δ < T₂ by linarith))
    rw [logSpread_eq hδ.le (by linarith)] at this
    linarith
  · exact inv_anti₀ (by linarith [ht.1]) (by linarith [ht.2])
  · have h₃ : 0 < t - δ := by linarith [ht.1]
    rw [w (by linarith), w (by linarith [ht.1])]
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos h₃ (by linarith)) ?_
    exact mul_le_mul (by linarith [ht.2]) (by linarith [ht.2]) (by linarith) h₂.le
  · have h₃ : δ < t := by linarith [ht.1]
    have := mul_le_mul_of_nonneg_left (logSpread_anti hδ.le h₃ ht.2) hn
    rw [logSpread_eq hδ.le h₃, logSpread_eq hδ.le (by linarith)] at this
    linarith

theorem slopeFloor_eq (hδ : 0 ≤ δ) (hT : δ < T) (hT₂ : δ < T₂) :
    slopeFloor (fun T => n * log (T - δ) - ε) (fun T => n * log (T + δ) + ε)
      (fun T => (T - δ)⁻¹) (fun T => (T + δ)⁻¹) β T₂ T = coldFloor n δ ε β T₂ T := by
  rw [slopeFloor, coldFloor, logSpread_eq hδ hT, logSpread_eq hδ hT₂]
  congr 1
  ring

theorem interceptRadius_eq (hδ : 0 ≤ δ) (hT₂ : δ < T₂) (b : ℝ) :
    interceptRadius (fun T => n * log (T - δ) - ε) (fun T => n * log (T + δ) + ε)
      (fun T => (T - δ)⁻¹) (fun T => (T + δ)⁻¹) β T₂ b = hotRadius n δ ε β T₂ b := by
  rw [interceptRadius, hotRadius, logSpread_eq hδ hT₂]
  ring

/-- **Exact least error of one design.** A design in the window that contains the hot end has least
error `hotRadius` at the largest `coldFloor` among its runs. -/
theorem isLeast_settingError (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ ≤ T₂)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hx : ∀ i, x i ∈ Set.Icc T₁ T₂) (ht : T ∈ Set.range x)
    (hh : T₂ ∈ Set.range x) (hmax : ∀ i, coldFloor n δ ε β T₂ (x i) ≤ coldFloor n δ ε β T₂ T) :
    IsLeast (settingError n δ ε (Set.Icc α β) x)
      (hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T))) := by
  have hx' : ∀ i, δ < x i := fun i => hT₁.trans_le (hx i).1
  have hT' : δ < T := by obtain ⟨i, rfl⟩ := ht; exact hx' i
  have hT₂ : δ < T₂ := by linarith
  rw [settingError_eq (K := Set.Icc α β) hn hδ.le hε (fun b hb => hα.trans hb.1) hx',
    ← interceptRadius_eq hδ.le hT₂, ← slopeFloor_eq hδ.le hT' hT₂]
  refine isLeast_intervalError (isAnchor_hot hn hδ hε hT₁ hT) hα hαβ hx ht hh fun i => ?_
  rw [slopeFloor_eq hδ.le (hx' i) hT₂, slopeFloor_eq hδ.le hT' hT₂]
  exact hmax i

/-- **Exact least error over the window**, when `T` has the largest `coldFloor`. -/
theorem isLeast_settingDesignError (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hT : T ∈ Set.Icc T₁ T₂)
    (hmax : ∀ r ∈ Set.Icc T₁ T₂, coldFloor n δ ε β T₂ r ≤ coldFloor n δ ε β T₂ T) :
    IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
        B ∈ settingError n δ ε (Set.Icc α β) x}
      (hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T))) := by
  have h₁₂ : T₁ ≤ T₂ := hT.1.trans hT.2
  have hT₂ : δ < T₂ := by linarith
  have hT' : δ < T := by linarith [hT.1]
  have key := isLeast_intervalDesignError (isAnchor_hot hn hδ hε hT₁ h₁₂) hα hαβ hT fun r hr => by
    rw [slopeFloor_eq hδ.le (by linarith [hr.1]) hT₂, slopeFloor_eq hδ.le hT' hT₂]
    exact hmax r hr
  rw [interceptRadius_eq hδ.le hT₂, slopeFloor_eq hδ.le hT' hT₂] at key
  convert key using 1
  ext B
  refine exists_congr fun m => exists_congr fun x => and_congr_right fun hx => ?_
  rw [settingError_eq (K := Set.Icc α β) hn hδ.le hε (fun b hb => hα.trans hb.1)
    fun i => hT₁.trans_le (hx i).1]

/-- **The exact least error always exists and two runs attain it.** One run is at the hot end; the
other maximizes `coldFloor` over the window. -/
theorem exists_isLeast_settingDesignError (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ ≤ T₂) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    ∃ T ∈ Set.Icc T₁ T₂,
      (∀ r ∈ Set.Icc T₁ T₂, coldFloor n δ ε β T₂ r ≤ coldFloor n δ ε β T₂ T) ∧
      hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T)) ∈
        settingError n δ ε (Set.Icc α β) ![T, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ settingError n δ ε (Set.Icc α β) x}
        (hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T))) := by
  have hc : ContinuousOn (coldFloor n δ ε β T₂) (Set.Icc T₁ T₂) := by
    have h₁ : ∀ t ∈ Set.Icc T₁ T₂, t + δ ≠ 0 := fun t ht => by linarith [ht.1]
    have h₂ : ∀ t ∈ Set.Icc T₁ T₂, t - δ ≠ 0 := fun t ht => by linarith [ht.1]
    have h₃ : ∀ t ∈ Set.Icc T₁ T₂, (t + δ) / (t - δ) ≠ 0 := fun t ht =>
      div_ne_zero (h₁ t ht) (h₂ t ht)
    have h₄ : ∀ t ∈ Set.Icc T₁ T₂, (t - δ)⁻¹ - (T₂ + δ)⁻¹ ≠ 0 := fun t ht =>
      (sub_pos.2 (inv_strictAnti₀ (by linarith [ht.1]) (by linarith [ht.2]))).ne'
    have ca : ContinuousOn (fun t : ℝ => t + δ) (Set.Icc T₁ T₂) := by fun_prop
    have cs : ContinuousOn (fun t : ℝ => t - δ) (Set.Icc T₁ T₂) := by fun_prop
    unfold coldFloor logSpread
    exact ((((continuousOn_const.mul ((ca.inv₀ h₁).sub continuousOn_const)).sub
      continuousOn_const).sub (continuousOn_const.mul ((ca.div cs h₂).log h₃))).sub
      continuousOn_const).div ((cs.inv₀ h₂).sub continuousOn_const) h₄
  obtain ⟨T, hT', hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨T₁, le_rfl, hT⟩ hc
  refine ⟨T, hT', fun r hr => hmax hr, ?_, isLeast_settingDesignError hn hδ hε hT₁ hα hαβ hT'
    fun r hr => hmax hr⟩
  refine (isLeast_settingError hn hδ hε hT₁ hT hα hαβ (T := T) ?_ ⟨0, rfl⟩ ⟨1, rfl⟩ ?_).1
  · simpa [Fin.forall_fin_two] using ⟨hT', hT⟩
  · simpa [Fin.forall_fin_two] using hmax ⟨hT, le_rfl⟩

/-- A design in the window that contains `T` and the hot end guarantees `hotRadius` at `T`. -/
theorem hotRadius_mem (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ ≤ T₂)
    (hα : 0 ≤ α) (hx : ∀ i, x i ∈ Set.Icc T₁ T₂) (ht : T ∈ Set.range x) (hh : T₂ ∈ Set.range x) :
    hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T)) ∈
      settingError n δ ε (Set.Icc α β) x := by
  have hx' : ∀ i, δ < x i := fun i => hT₁.trans_le (hx i).1
  have hT' : δ < T := by obtain ⟨i, rfl⟩ := ht; exact hx' i
  have hT₂ : δ < T₂ := by linarith
  rw [settingError_eq (K := Set.Icc α β) hn hδ.le hε (fun b hb => hα.trans hb.1) hx',
    ← interceptRadius_eq hδ.le hT₂, ← slopeFloor_eq hδ.le hT' hT₂]
  exact interceptRadius_mem (isAnchor_hot hn hδ hε hT₁ hT) hα hx ht hh

/-- If no run has a `coldFloor` above `b`, every guaranteed error is at least `hotRadius` at `b`. -/
theorem hotRadius_le (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ ≤ T₂)
    (hα : 0 ≤ α) {b : ℝ} (hαb : α ≤ b) (hbβ : b ≤ β) (hx : ∀ i, x i ∈ Set.Icc T₁ T₂)
    (hb : ∀ i, coldFloor n δ ε β T₂ (x i) ≤ b) {B : ℝ}
    (hB : B ∈ settingError n δ ε (Set.Icc α β) x) : hotRadius n δ ε β T₂ b ≤ B := by
  have hx' : ∀ i, δ < x i := fun i => hT₁.trans_le (hx i).1
  have hT₂ : δ < T₂ := by linarith
  rw [settingError_eq (K := Set.Icc α β) hn hδ.le hε (fun b hb => hα.trans hb.1) hx'] at hB
  rw [← interceptRadius_eq hδ.le hT₂]
  refine interceptRadius_le (isAnchor_hot hn hδ hε hT₁ hT) hα hαb hbβ hx (fun i => ?_) hB
  rw [slopeFloor_eq hδ.le (hx' i) hT₂]
  exact hb i

/-- The floor never exceeds the slope cap. -/
theorem coldFloor_le_cap (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hT : δ < T)
    (hT₂ : T ≤ T₂) : coldFloor n δ ε β T₂ T ≤ β := by
  rw [← slopeFloor_eq hδ.le hT (hT.trans_le hT₂)]
  exact slopeFloor_le (isAnchor_hot hn hδ hε hT hT₂) hβ ⟨le_rfl, hT₂⟩

/-- A second run at the hot end excludes no slope. -/
theorem coldFloor_hot_nonpos (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hT₂ : δ < T₂) :
    coldFloor n δ ε β T₂ T₂ ≤ 0 := by
  have h := (inv_strictAnti₀ (show 0 < T₂ - δ by linarith) (show T₂ - δ < T₂ + δ by linarith)).le
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.2 h)
  have m₁ := mul_nonneg hn (logSpread_nonneg hδ.le hT₂)
  have m₂ := mul_nonneg hβ (sub_nonneg.2 h)
  linarith

/-- The part of `coldFloor` proportional to the slope cap. -/
def coldGain (δ T₂ T : ℝ) : ℝ := (T₂ - T - 2 * δ) * (T - δ) / ((T₂ - T + 2 * δ) * (T + δ))

/-- `coldFloor` is the slope cap times `coldGain`, less the cost of the reading and log errors. -/
theorem coldFloor_eq (hδ : 0 < δ) (hT : δ < T) (hT₂ : T ≤ T₂) :
    coldFloor n δ ε β T₂ T = β * ((T₂ + δ) / (T₂ - δ) * coldGain δ T₂ T) -
      ((4 * ε + n * logSpread δ T₂) * (T - δ) + n * ((T - δ) * logSpread δ T)) *
        ((T₂ + δ) / (T₂ - T + 2 * δ)) := by
  have h₁ : T - δ ≠ 0 := by linarith
  have h₂ : T + δ ≠ 0 := by linarith
  have h₃ : T₂ - δ ≠ 0 := by linarith
  have h₄ : T₂ + δ ≠ 0 := by linarith
  have h₅ : T₂ - T + 2 * δ ≠ 0 := by linarith
  have h₆ : (T - δ)⁻¹ - (T₂ + δ)⁻¹ = (T₂ - T + 2 * δ) / ((T - δ) * (T₂ + δ)) := by
    field_simp; ring
  have h₇ : (T + δ)⁻¹ - (T₂ - δ)⁻¹ = (T₂ - T - 2 * δ) / ((T + δ) * (T₂ - δ)) := by
    field_simp; ring
  rw [coldFloor, coldGain, h₆, h₇]
  field_simp
  ring

/-- The comparison that decides which cold setting is better for large slope caps. -/
theorem coldGain_sub (hδ : 0 < δ) (hT₁ : δ < T₁) (h : T₁ ≤ T) (hT₂ : T ≤ T₂) :
    coldGain δ T₂ T₁ - coldGain δ T₂ T =
      2 * δ * (T - T₁) * (2 * T * T₁ + 2 * δ ^ 2 - (T₂ - T) * (T₂ - T₁)) /
        ((T₂ - T₁ + 2 * δ) * (T₁ + δ) * ((T₂ - T + 2 * δ) * (T + δ))) := by
  have h₁ : T₂ - T₁ + 2 * δ ≠ 0 := by linarith
  have h₂ : T₁ + δ ≠ 0 := by linarith
  have h₃ : T₂ - T + 2 * δ ≠ 0 := by linarith
  have h₄ : T + δ ≠ 0 := by linarith
  rw [coldGain, coldGain]
  field_simp
  ring

/-- On a window with `(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2` the cold end has the largest
`coldFloor`, for every reading error, power and slope cap. -/
theorem coldFloor_le (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hT₁ : δ < T₁)
    (hw : (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2) (hT : T ∈ Set.Icc T₁ T₂) :
    coldFloor n δ ε β T₂ T ≤ coldFloor n δ ε β T₂ T₁ := by
  obtain ⟨h₁, h₂⟩ := hT
  have hT₂ : δ < T₂ := by linarith
  have hL := logSpread_nonneg hδ.le hT₂
  have hgain : coldGain δ T₂ T ≤ coldGain δ T₂ T₁ := by
    rw [← sub_nonneg, coldGain_sub hδ hT₁ h₁ h₂]
    have k₁ : 0 < T₂ - T₁ + 2 * δ := by linarith
    have k₂ : 0 < T₁ + δ := by linarith
    have k₄ : 0 < T + δ := by linarith
    have k₅ : 0 ≤ 2 * T * T₁ + 2 * δ ^ 2 - (T₂ - T) * (T₂ - T₁) := by nlinarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) k₅)
      (mul_pos (mul_pos k₁ k₂) (mul_pos (by linarith) k₄)).le
  rw [coldFloor_eq hδ (by linarith) h₂, coldFloor_eq hδ hT₁ (h₁.trans h₂)]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain
    (div_nonneg (by linarith) (by linarith))) hβ) ?_
  have hc : (T₂ + δ) / (T₂ - T₁ + 2 * δ) ≤ (T₂ + δ) / (T₂ - T + 2 * δ) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  refine mul_le_mul ?_ hc (div_nonneg (by linarith) (by linarith)) ?_
  · have m₁ := mul_le_mul_of_nonneg_left (mul_logSpread_le hδ.le hT₁ h₁) hn
    have m₂ := mul_le_mul_of_nonneg_left (show T₁ - δ ≤ T - δ by linarith)
      (show 0 ≤ 4 * ε + n * logSpread δ T₂ by positivity)
    linarith
  · have m₁ := logSpread_nonneg hδ.le (show δ < T by linarith)
    have m₂ : 0 ≤ T - δ := by linarith
    positivity

/-- **When the two ends are best.** On a window with `(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2` the
runs at `T₁` and `T₂` attain the least worst-case error over all finite designs and estimators. -/
theorem isLeast_settingDesignError_ends (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ ≤ T₂) (hw : (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T₁)) ∈
        settingError n δ ε (Set.Icc α β) ![T₁, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ settingError n δ ε (Set.Icc α β) x}
        (hotRadius n δ ε β T₂ (max α (coldFloor n δ ε β T₂ T₁))) :=
  ⟨hotRadius_mem hn hδ hε hT₁ hT hα (by simp [Fin.forall_fin_two, hT]) ⟨0, rfl⟩ ⟨1, rfl⟩,
    isLeast_settingDesignError hn hδ hε hT₁ hα hαβ ⟨le_rfl, hT⟩ fun _ hr =>
      coldFloor_le hn hδ hε (hα.trans hαβ) hT₁ hw hr⟩

/-- An interior setting with a higher `coldFloor` than the cold end lowers the guaranteed error. -/
theorem exists_lt_of_coldFloor_lt (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hT : T ∈ Set.Icc T₁ T₂)
    (h : max α (coldFloor n δ ε β T₂ T₁) < coldFloor n δ ε β T₂ T) {B : ℝ}
    (hB : B ∈ settingError n δ ε (Set.Icc α β) ![T₁, T₂]) :
    ∃ B' ∈ settingError n δ ε (Set.Icc α β) ![T₁, T, T₂], B' < B := by
  have h₁₂ : T₁ ≤ T₂ := hT.1.trans hT.2
  have hβ := hα.trans hαβ
  refine ⟨_, hotRadius_mem (T := T) hn hδ hε hT₁ h₁₂ hα ?_ ⟨1, rfl⟩ ⟨2, rfl⟩, ?_⟩
  · simpa [Fin.forall_fin_succ, h₁₂] using hT
  refine lt_of_lt_of_le ?_ (hotRadius_le (b := max α (coldFloor n δ ε β T₂ T₁)) hn hδ hε hT₁ h₁₂ hα
    (le_max_left _ _) (max_le hαβ (coldFloor_le_cap hn hδ hε hβ hT₁ h₁₂)) ?_ ?_ hB)
  · rw [max_eq_right ((le_max_left _ _).trans h.le), hotRadius, hotRadius]
    have := div_lt_div_of_pos_right h (show 0 < T₂ + δ by linarith)
    linarith
  · simp [Fin.forall_fin_two, h₁₂]
  · simpa [Fin.forall_fin_two] using
      Or.inl ((coldFloor_hot_nonpos hn hδ hε hβ (hT₁.trans_le h₁₂)).trans hα)

/-- **A third setting beats the two ends on wide windows.** If the window is wider than allowed by
`isLeast_settingDesignError_ends`, some interior setting strictly lowers every error that the two
ends guarantee, for every large enough slope cap. -/
theorem exists_interior_better (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ < T₂) (hw : 2 * T₁ ^ 2 + 2 * δ ^ 2 < (T₂ - T₁) ^ 2) (hα : 0 ≤ α) :
    ∃ T ∈ Set.Ioo T₁ T₂, ∃ β₀, ∀ β, β₀ ≤ β → α ≤ β ∧
      ∀ B ∈ settingError n δ ε (Set.Icc α β) ![T₁, T₂],
        ∃ B' ∈ settingError n δ ε (Set.Icc α β) ![T₁, T, T₂], B' < B := by
  obtain ⟨h, hh⟩ : ∃ h, h = ((T₂ - T₁) ^ 2 - 2 * T₁ ^ 2 - 2 * δ ^ 2) / (2 * (T₁ + T₂)) := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ div_pos (by linarith) (by linarith)
  have he : h * (2 * (T₁ + T₂)) = (T₂ - T₁) ^ 2 - 2 * T₁ ^ 2 - 2 * δ ^ 2 := by
    rw [hh, div_mul_cancel₀ _ (by linarith)]
  obtain ⟨T, rfl⟩ : ∃ T, h = T - T₁ := ⟨T₁ + h, by ring⟩
  have hq : 2 * T * T₁ + 2 * δ ^ 2 < (T₂ - T) * (T₂ - T₁) := by nlinarith
  have hTδ : δ < T := by linarith
  have hlt : T < T₂ := by
    have : 0 < (T₂ - T) * (T₂ - T₁) := lt_trans (by nlinarith) hq
    linarith [pos_of_mul_pos_left this (by linarith : 0 ≤ T₂ - T₁)]
  have hgap : 2 * δ < T₂ - T₁ := by nlinarith
  have hC : 0 < (T₂ + δ) / (T₂ - δ) := div_pos (by linarith) (by linarith)
  have hG₁ : 0 < coldGain δ T₂ T₁ :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hG : 0 < coldGain δ T₂ T - coldGain δ T₂ T₁ := by
    rw [← neg_sub, neg_pos, coldGain_sub hδ hT₁ (by linarith) hlt.le]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith))
      (by linarith)) (mul_pos (mul_pos (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith)))
  have hf := fun β => coldFloor_eq (n := n) (ε := ε) (β := β) hδ hTδ hlt.le
  have hf₁ := fun β => coldFloor_eq (n := n) (ε := ε) (β := β) hδ hT₁ hT.le
  generalize (T₂ + δ) / (T₂ - δ) = C at *
  generalize ((4 * ε + n * logSpread δ T₂) * (T - δ) + n * ((T - δ) * logSpread δ T)) *
    ((T₂ + δ) / (T₂ - T + 2 * δ)) = E at *
  generalize ((4 * ε + n * logSpread δ T₂) * (T₁ - δ) + n * ((T₁ - δ) * logSpread δ T₁)) *
    ((T₂ + δ) / (T₂ - T₁ + 2 * δ)) = E₁ at *
  refine ⟨T, ⟨by linarith, hlt⟩,
    (α + |E| + |E₁| + 1) / (C * (coldGain δ T₂ T - coldGain δ T₂ T₁)), fun β hβ => ?_⟩
  have hβ' := (div_le_iff₀ (mul_pos hC hG)).1 hβ
  have hβ0 : 0 ≤ β := le_trans (div_nonneg (by positivity) (mul_pos hC hG).le) hβ
  have hp := mul_nonneg hβ0 (mul_pos hC hG₁).le
  have k₁ : α < coldFloor n δ ε β T₂ T := by
    rw [hf]; linarith [le_abs_self E, abs_nonneg E₁]
  have k₂ : coldFloor n δ ε β T₂ T₁ < coldFloor n δ ε β T₂ T := by
    rw [hf, hf₁]; linarith [le_abs_self E, neg_abs_le E₁]
  have hαβ := k₁.le.trans (coldFloor_le_cap hn hδ hε hβ0 hTδ hlt.le)
  exact ⟨hαβ, fun B hB =>
    exists_lt_of_coldFloor_lt hn hδ hε hT₁ hα hαβ ⟨by linarith, hlt.le⟩ (max_lt k₁ k₂) hB⟩

/-- **The exact window condition.** The runs at the two ends are best for every slope cap exactly
when `(T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2`, whatever the reading error and the power. -/
theorem extremes_best_iff (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ < T₂)
    (hα : 0 ≤ α) :
    (∀ β, α ≤ β → ∃ B ∈ settingError n δ ε (Set.Icc α β) ![T₁, T₂],
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
          B ∈ settingError n δ ε (Set.Icc α β) x} B) ↔
      (T₂ - T₁) ^ 2 ≤ 2 * T₁ ^ 2 + 2 * δ ^ 2 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨T, hT', β, hβ⟩ := exists_interior_better hn hδ hε hT₁ hT (not_le.1 hw) hα
    obtain ⟨hαβ, hβ⟩ := hβ β le_rfl
    obtain ⟨B, hB, hleast⟩ := h β hαβ
    obtain ⟨B', hB', hlt⟩ := hβ B hB
    refine absurd (hleast.2 ⟨3, _, ?_, hB'⟩) (not_le.2 hlt)
    simp [Fin.forall_fin_succ, hT.le, hT'.1.le, hT'.2.le]
  · intro hw β hαβ
    exact ⟨_, isLeast_settingDesignError_ends hn hδ hε hT₁ hT.le hw hα hαβ⟩

/-- Falling affine laws on the line of reciprocal settings. -/
def fallingLaws : Set ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ) := {f | f 1 ≤ f 0}

/-- With exact settings the problem is the recovery of an affine function at zero from its values
at the reciprocal settings. -/
theorem settingError_exact :
    settingError n 0 ε (Set.Ici 0) x = BoundedErrorRecovery.guaranteedError
      (fun i => BoundedErrorRecovery.evalAt fun _ : Fin 1 => (x i)⁻¹)
      (BoundedErrorRecovery.evalAt 0) fallingLaws ε := by
  have hf : ∀ (f : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) (c : ℝ), f (fun _ => c) = f 0 - (f 0 - f 1) * c := by
    intro f c
    have h := f.apply_lineMap 0 1 c
    have e : AffineMap.lineMap (0 : Fin 1 → ℝ) 1 c = fun _ => c := by
      ext; simp [AffineMap.lineMap_apply]
    rw [e, AffineMap.lineMap_apply] at h
    rw [h]
    simp only [vsub_eq_sub, smul_eq_mul, vadd_eq_add]
    ring
  ext B
  constructor
  · rintro ⟨est, h⟩
    refine ⟨fun z => est fun i => z i + n * log (x i), fun f hK z hz => ?_⟩
    refine h (f 0, f 0 - f 1) _ ⟨sub_nonneg.2 hK, fun i => ⟨x i, by simp, ?_⟩⟩
    have := hz i
    rw [BoundedErrorRecovery.evalAt_apply, hf] at this
    simp only [reciprocalLaw, div_eq_mul_inv]
    convert this using 2
    ring
  · rintro ⟨est, h⟩
    refine ⟨fun z => est fun i => z i - n * log (x i), fun θ z hz => ?_⟩
    obtain ⟨hb, hz⟩ := hz
    let f : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
      AffineMap.const ℝ _ θ.1 -
        (θ.2 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).toAffineMap
    have h₀ : ∀ y, f y = θ.1 - θ.2 * y 0 := fun y => by simp [f]
    have := h f (by simpa [fallingLaws, h₀] using hb) (fun i => z i - n * log (x i)) fun i => ?_
    · simpa [h₀] using this
    · obtain ⟨t, ht, hr⟩ := hz i
      obtain rfl : t = x i := by simpa [sub_eq_zero] using ht
      rw [BoundedErrorRecovery.evalAt_apply, h₀]
      simp only [reciprocalLaw, div_eq_mul_inv] at hr
      convert hr using 2
      ring

/-- **Exact settings, an instance of the earlier box theorem.** With exact settings in `[T₁, T₂]`
and any slope `b ≥ 0`, the least worst-case error over all finite designs and all estimators is
`ε * ((T₂ + T₁) / (T₂ - T₁))`. -/
theorem isLeast_exactDesignError (hε : 0 ≤ ε) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
        B ∈ settingError n 0 ε (Set.Ici 0) x} (ε * ((T₂ + T₁) / (T₂ - T₁))) := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have key := BoundedErrorRecovery.isLeast_boxDesignError (κ := Fin 1) (p := fun _ => T₂⁻¹)
    (r := fun _ => T₂ / T₁) (fun _ => by positivity) (j₀ := 0) ((one_lt_div hT₁).2 hT)
    (fun _ => le_rfl) hε (K := fallingLaws) fun d => by
      refine ⟨(-|d 1 - d 0| • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).toAffineMap,
        ?_, ?_⟩
      · simp only [fallingLaws, Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply,
          LinearMap.coe_toAffineMap, LinearMap.smul_apply, LinearMap.proj_apply, Pi.one_apply,
          Pi.zero_apply, smul_eq_mul]
        linarith [le_abs_self (d 1 - d 0)]
      · simp only [fallingLaws, Set.mem_ofPred_eq, FunLike.coe_sub, Pi.sub_apply,
          LinearMap.coe_toAffineMap, LinearMap.smul_apply, LinearMap.proj_apply, Pi.one_apply,
          Pi.zero_apply, smul_eq_mul]
        linarith [neg_abs_le (d 1 - d 0)]
  have hv : (T₂ / T₁ + 1) / (T₂ / T₁ - 1) = (T₂ + T₁) / (T₂ - T₁) := by
    have : T₂ - T₁ ≠ 0 := by linarith
    field_simp
  rw [hv] at key
  convert key using 1
  ext B
  refine exists_congr fun m => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hB⟩
    have hx' : ∀ i, 0 < x i := fun i => hT₁.trans_le (hx i).1
    rw [settingError_exact] at hB
    refine ⟨_, fun i => ⟨fun _ => inv_anti₀ (hx' i) (hx i).2, fun _ => ?_⟩, hB⟩
    simpa [div_mul_eq_mul_div, hT₂.ne'] using inv_anti₀ hT₁ (hx i).1
  · rintro ⟨y, hy, hB⟩
    have h₁ : ∀ i, T₂⁻¹ ≤ y i 0 := fun i => (hy i).1 0
    have h₂ : ∀ i, y i 0 ≤ T₁⁻¹ := fun i => by
      simpa [div_mul_eq_mul_div, hT₂.ne'] using (hy i).2 0
    have h₃ : ∀ i, 0 < y i 0 := fun i => (inv_pos.2 hT₂).trans_le (h₁ i)
    refine ⟨fun i => (y i 0)⁻¹, fun i => ⟨?_, ?_⟩, ?_⟩
    · exact (le_inv_comm₀ hT₁ (h₃ i)).2 (h₂ i)
    · exact (inv_le_comm₀ (h₃ i) hT₂).2 (h₁ i)
    · rw [settingError_exact]
      convert hB using 4 with i
      ext j
      rw [inv_inv, Subsingleton.elim j 0]

end

end FormalChem.Foundations.ReciprocalReadingRecovery
