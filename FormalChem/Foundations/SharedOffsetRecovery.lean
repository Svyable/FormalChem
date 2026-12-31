module

public import FormalChem.Foundations.ReciprocalReadingRecovery
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The intercept of a reciprocal law when all settings share one unknown offset

A reading at true setting `t` is `s + n * log t - b / t`, to within `ε`, with unknown intercept `s`
and unknown slope `b ≥ 0`. Every nominal setting is wrong by the same unknown offset `c` with
`|c| ≤ δ`, as when all temperatures come from one badly calibrated thermometer. The slope has no
known upper bound.

* `offsetError_eq_empty`: with at most two distinct settings no estimator guarantees any finite
  error for the intercept, even if the readings are exact.
* `three_mem_offsetError`: three distinct settings guarantee an explicit finite error.
* `offsetRadius_le`: no finite design in `[T₁, T₂]` guarantees less than `offsetRadius`, which is
  `ε * (2 * κ ^ 2 - 1)` with `κ = (T₁ + T₂ + 2 * δ) / (T₂ - T₁)`.
* `isLeast_offsetDesignError`: that value is attained by the two ends and `middleSetting`, provided
  `n * δ ^ 2 ≤ 2 * ε * (T₁ * (T₁ - δ))`. For `n = 0` this always holds.
* `offsetRadius_max_mem`: without the proviso the same three settings still guarantee the value
  with `ε` raised to the threshold.

## Provenance
In the coordinate `1 / (T + δ)` the extremal function is the quadratic Chebyshev polynomial, and
the three settings are its extrema; for polynomial extrapolation this design is due to Hoel and
Levine (1964). The least error is a two-point bound of optimal recovery (Smolyak; Micchelli and
Rivlin). The proofs here are self-contained.

## Physical Scope
- Settings are positive real numbers and true settings stay positive because `δ < T₁`.
- Errors are deterministic bounds; no distribution is assumed.
-/

@[expose] public section

namespace FormalChem.Foundations.SharedOffsetRecovery

open FormalChem.Foundations.IntervalReadingRecovery
open FormalChem.Foundations.ReciprocalReadingRecovery
open Real

noncomputable section

variable {ι : Type*} {n δ ε T₁ T₂ Tm B : ℝ} {x : ι → ℝ}

/-- The state `θ = (s, b)` has `b ≥ 0` and can produce the record `z` when one offset `c`, at most
`δ` in size, is added to every nominal setting and each reading is within `ε`. -/
def OffsetReading (n δ ε : ℝ) (x : ι → ℝ) (θ : ℝ × ℝ) (z : ι → ℝ) : Prop :=
  0 ≤ θ.2 ∧ ∃ c, |c| ≤ δ ∧ ∀ i, |z i - reciprocalLaw n θ.1 θ.2 (x i + c)| ≤ ε

/-- The errors that some estimator guarantees for the intercept under a shared offset. -/
def offsetError (n δ ε : ℝ) (x : ι → ℝ) : Set ℝ := recoveryError (OffsetReading n δ ε x) Prod.fst

/-- Two states share a record exactly when their laws differ by at most `2 * ε` at every run. -/
theorem mem_offsetError_iff :
    B ∈ offsetError n δ ε x ↔ ∀ D b b' c c', 0 ≤ b → 0 ≤ b' → |c| ≤ δ → |c'| ≤ δ →
      (∀ i, |reciprocalLaw n D b' (x i + c') - reciprocalLaw n 0 b (x i + c)| ≤ 2 * ε) →
        D ≤ 2 * B := by
  rw [offsetError, mem_recoveryError_iff]
  constructor
  · intro h D b b' c c' hb hb' hc hc' hD
    have := h (0, b) (D, b') (fun i =>
      (reciprocalLaw n D b' (x i + c') + reciprocalLaw n 0 b (x i + c)) / 2)
      ⟨hb, c, hc, fun i => ?_⟩ ⟨hb', c', hc', fun i => ?_⟩
    · simpa using this
    · have := abs_le.1 (hD i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := abs_le.1 (hD i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rintro h ⟨s, b⟩ ⟨s', b'⟩ z ⟨hb, c, hc, hz⟩ ⟨hb', c', hc', hz'⟩
    refine h _ b b' c c' hb hb' hc hc' fun i => ?_
    have h₁ := abs_le.1 (hz i)
    have h₂ := abs_le.1 (hz' i)
    simp only [reciprocalLaw] at h₁ h₂ ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Two settings are never enough.** If all runs are at two nominal settings, a shared offset
error rules out every finite guarantee for the intercept, even with exact readings. -/
theorem offsetError_eq_empty (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ < T₂)
    (hx : ∀ i, x i = T₁ ∨ x i = T₂) : offsetError n δ ε x = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [mem_offsetError_iff] at hB
  have p₁ : 0 < T₁ := by linarith
  have p₂ : 0 < T₂ := by linarith
  set g₁ := n * (log (T₁ + δ) - log T₁) with hg₁
  set g₂ := n * (log (T₂ + δ) - log T₂) with hg₂
  have k₁ : 0 ≤ g₁ := mul_nonneg hn (sub_nonneg.2 (log_le_log p₁ (by linarith)))
  have k₂ : 0 ≤ g₂ := mul_nonneg hn (sub_nonneg.2 (log_le_log p₂ (by linarith)))
  have hΔ : 0 < T₂ - T₁ := by linarith
  -- a gap `D` in the intercept too large for `B`, and the slopes that hide it
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * |B| + 1 + (T₁ + δ) * g₁ / (T₂ - T₁) := ⟨_, rfl⟩
  have hq : 0 ≤ (T₁ + δ) * g₁ / (T₂ - T₁) := by positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDΔ : (T₁ + δ) * g₁ ≤ D * (T₂ - T₁) := by
    have e : D * (T₂ - T₁) = (2 * |B| + 1) * (T₂ - T₁) + (T₁ + δ) * g₁ := by
      rw [hD, add_mul _ _ (T₂ - T₁), div_mul_cancel₀ _ hΔ.ne']
    have : 0 ≤ (2 * |B| + 1) * (T₂ - T₁) := by positivity
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = T₁ * T₂ * (D * (T₂ - T₁) + (T₂ + δ) * g₂ - (T₁ + δ) * g₁) /
      (δ * (T₂ - T₁)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 ≤ (T₂ + δ) * g₂ := by positivity
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  obtain ⟨b', hb'⟩ : ∃ b', b' = (T₁ + δ) * (D + g₁) + b * (T₁ + δ) / T₁ := ⟨_, rfl⟩
  have hb'0 : 0 ≤ b' := by rw [hb']; positivity
  have e₁ : D + g₁ - b' / (T₁ + δ) + b / T₁ = 0 := by
    rw [hb']
    have : T₁ + δ ≠ 0 := by linarith
    field_simp
    ring
  have e₂ : D + g₂ - b' / (T₂ + δ) + b / T₂ = 0 := by
    rw [hb', hb]
    have : T₂ + δ ≠ 0 := by linarith
    have : T₂ - T₁ ≠ 0 := hΔ.ne'
    field_simp
    ring
  have := hB D b b' 0 δ hb0 hb'0 (by simpa using hδ.le) (abs_of_pos hδ).le fun i => by
    have h0 : reciprocalLaw n D b' (x i + δ) - reciprocalLaw n 0 b (x i + 0) = 0 := by
      rcases hx i with h | h
      · refine Eq.trans ?_ e₁; rw [h, hg₁]; simp only [reciprocalLaw, add_zero]; ring
      · refine Eq.trans ?_ e₂; rw [h, hg₂]; simp only [reciprocalLaw, add_zero]; ring
    rw [h0]
    simpa using hε
  rw [hD] at this
  linarith [le_abs_self B]

/-- The least error over all designs in `[T₁, T₂]` under a shared offset of size at most `δ`. -/
def offsetRadius (δ ε T₁ T₂ : ℝ) : ℝ := ε * (2 * ((T₁ + T₂ + 2 * δ) / (T₂ - T₁)) ^ 2 - 1)

/-- The third setting of the best design: after adding `δ`, the harmonic mean of the ends. -/
def middleSetting (δ T₁ T₂ : ℝ) : ℝ := 2 * (T₁ + δ) * (T₂ + δ) / (T₁ + T₂ + 2 * δ) - δ

/-- **Lower bound for every finite design in the window and every estimator.** -/
theorem offsetRadius_le (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ < T₂) (hx : ∀ i, x i ∈ Set.Icc T₁ T₂) (hB : B ∈ offsetError n δ ε x) :
    offsetRadius δ ε T₁ T₂ ≤ B := by
  rw [mem_offsetError_iff] at hB
  have hΔ : 0 < T₂ - T₁ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (T₁ + T₂ + 2 * δ) / (T₂ - T₁) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ, one_le_div hΔ]; linarith
  have hB0 : 0 ≤ B := by
    have := hB 0 0 0 0 0 le_rfl le_rfl (by simpa using hδ.le) (by simpa using hδ.le) fun i => by
      simpa using hε
    linarith
  rw [offsetRadius, ← hκ]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * κ ^ 2 - 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  rw [← hM]
  by_contra! hlt
  have hR : 0 < ε * M := hB0.trans_lt hlt
  have hε : 0 < ε := pos_of_mul_pos_left hR (by linarith)
  -- aim at a fraction `l < 1` of the bound, still above `B`
  obtain ⟨l, hl0, hl1, hl⟩ : ∃ l, 0 < l ∧ l < 1 ∧ B < l * (ε * M) := by
    have hr : B / (ε * M) < 1 := (div_lt_one hR).2 hlt
    have hr0 : 0 ≤ B / (ε * M) := by positivity
    refine ⟨(B / (ε * M) + 1) / 2, by linarith, by linarith, ?_⟩
    rw [← div_lt_iff₀ hR]
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = (T₁ + δ) * (T₂ + δ) / (T₂ - T₁) := ⟨_, rfl⟩
  have p₁ : 0 < T₁ := by linarith
  have hg0 : 0 < g := by rw [hg]; exact div_pos (mul_pos (by linarith) (by linarith)) hΔ
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * l * ε * (8 * g ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hC : 0 < a / T₁ ^ 3 + n / T₁ := by positivity
  obtain ⟨w, hw0, hwδ, hwC⟩ : ∃ w, 0 < w ∧ w ≤ δ ∧ w * (a / T₁ ^ 3 + n / T₁) ≤ 2 * ε * (1 - l) := by
    have : 0 < 2 * ε * (1 - l) / (a / T₁ ^ 3 + n / T₁) :=
      div_pos (mul_pos (by linarith) (by linarith)) hC
    exact ⟨min δ _, lt_min hδ this, min_le_left _ _, (le_div_iff₀ hC).1 (min_le_right _ _)⟩
  have := hB (2 * l * ε * M) (a / w) (a / w + 2 * l * ε * (8 * g * κ)) (δ - w) δ (by positivity)
    (by have : 0 < κ := by linarith
        positivity)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_of_pos hδ).le fun i => by
    obtain ⟨h₁, h₂⟩ := hx i
    obtain ⟨Y, hY⟩ : ∃ Y, Y = x i + δ := ⟨_, rfl⟩
    have hYw : T₁ ≤ Y - w := by linarith
    have hY0 : 0 < Y := by linarith
    have hYw0 : 0 < Y - w := by linarith
    obtain ⟨q, hq⟩ : ∃ q, q = 2 * g / Y - κ := ⟨_, rfl⟩
    have hq2 : q ^ 2 ≤ 1 := by
      have e : q = (2 * (T₁ + δ) * (T₂ + δ) - (T₁ + T₂ + 2 * δ) * Y) / ((T₂ - T₁) * Y) := by
        rw [hq, hg, hκ]; field_simp
      rw [sq_le_one_iff_abs_le_one, e, abs_div, abs_of_pos (mul_pos hΔ hY0),
        div_le_one (mul_pos hΔ hY0), abs_le]
      constructor <;> nlinarith
    have hlog : log Y - log (Y - w) ≤ w / T₁ := by
      rw [← log_div hY0.ne' hYw0.ne']
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      have : Y / (Y - w) - 1 = w / (Y - w) := by field_simp; ring
      rw [this]
      exact div_le_div_of_nonneg_left hw0.le p₁ hYw
    have hlog0 : 0 ≤ log Y - log (Y - w) := sub_nonneg.2 (log_le_log hYw0 (by linarith))
    have hrem : a * w / (Y ^ 2 * (Y - w)) ≤ w * (a / T₁ ^ 3) := by
      rw [← mul_div_assoc, mul_comm w a]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ p₁.le (by linarith) 2) hYw p₁.le (by positivity)
    have hrem0 : 0 ≤ a * w / (Y ^ 2 * (Y - w)) := by positivity
    have key : reciprocalLaw n (2 * l * ε * M) (a / w + 2 * l * ε * (8 * g * κ)) (x i + δ) -
        reciprocalLaw n 0 (a / w) (x i + (δ - w)) = 2 * l * ε * (2 * q ^ 2 - 1) +
          a * w / (Y ^ 2 * (Y - w)) + n * (log Y - log (Y - w)) := by
      have e : x i + (δ - w) = Y - w := by rw [hY]; ring
      rw [e, ← hY, reciprocalLaw, reciprocalLaw, hq, hM, ha]
      field_simp
      ring
    rw [key, abs_le]
    have m₁ := mul_le_mul_of_nonneg_left hlog hn
    have m₂ := mul_nonneg hn hlog0
    have m₃ : 0 < 2 * l * ε := by positivity
    have m₄ : n * (w / T₁) = w * (n / T₁) := by ring
    have : 2 * l * ε ≤ 2 * ε := by nlinarith
    constructor <;> nlinarith [sq_nonneg q]
  linarith

/-- Averaging `1 / X` over the two ends integrates it up to a cubic error. -/
theorem abs_log_sub_le {m X X' : ℝ} (hm : 0 < m) (hX : m ≤ X) (hX' : m ≤ X') :
    X * X' * |log X' - log X - (X' - X) * (X⁻¹ + X'⁻¹) / 2| ≤ |X' - X| ^ 3 / (4 * m) := by
  wlog h : X ≤ X' generalizing X X'
  · have := this hX' hX (le_of_not_ge h)
    rw [abs_sub_comm X' X, mul_comm X X']
    convert this using 2
    rw [← abs_neg]
    congr 1
    ring
  have p : 0 < X := hm.trans_le hX
  have p' : 0 < X' := hm.trans_le hX'
  have hx : 1 ≤ X' / X := (one_le_div p).2 h
  have hup : log X' - log X ≤ (X' - X) * (X⁻¹ + X'⁻¹) / 2 := by
    rw [← log_div p'.ne' p.ne']
    have := self_le_sinh_iff.2 (log_nonneg hx)
    rw [sinh_log (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hlo : 2 * (X' - X) / (X' + X) ≤ log X' - log X := by
    rcases h.eq_or_lt with rfl | h
    · simp
    have : 0 < X' - X := sub_pos.2 h
    have hs := hasSum_log_one_add_inv (a := X / (X' - X)) (by positivity)
    have := le_hasSum hs 0 fun k _ => by positivity
    have e : 1 + (X / (X' - X))⁻¹ = X' / X := by field_simp; ring
    rw [e, log_div p'.ne' p.ne'] at this
    refine le_trans (le_of_eq ?_) this
    have : 2 * (X / (X' - X)) + 1 = (X' + X) / (X' - X) := by field_simp; ring
    rw [this]
    simp
    ring
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (sub_nonneg.2 h)]
  have h₁ : -(log X' - log X - (X' - X) * (X⁻¹ + X'⁻¹) / 2) ≤
      (X' - X) ^ 3 / (2 * (X * X') * (X' + X)) := by
    have : (X' - X) ^ 3 / (2 * (X * X') * (X' + X)) =
        (X' - X) * (X⁻¹ + X'⁻¹) / 2 - 2 * (X' - X) / (X' + X) := by field_simp; ring
    linarith
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have : X * X' * ((X' - X) ^ 3 / (2 * (X * X') * (X' + X))) = (X' - X) ^ 3 / (2 * (X' + X)) := by
    field_simp
  rw [this]
  exact div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.2 h) 3) (by linarith) (by linarith)

/-- The cost of one run, for any two offsets, is largest when both equal `δ`. -/
theorem run_cost_le (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hT₁ : δ < T₁)
    (hthr : n * δ ^ 2 ≤ 2 * ε * (T₁ * (T₁ - δ))) {T c c' : ℝ} (hT : T₁ ≤ T) (hc : |c| ≤ δ)
    (hc' : |c'| ≤ δ) :
    (T + c) * (T + c') * (2 * ε + n * |log (T + c') - log (T + c) -
      ((T + c') - (T + c)) * ((T + c)⁻¹ + (T + c')⁻¹) / 2|) ≤ 2 * ε * (T + δ) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  obtain ⟨h₃, h₄⟩ := abs_le.1 hc'
  have hm : 0 < T₁ - δ := by linarith
  have hlog := mul_le_mul_of_nonneg_left (abs_log_sub_le hm (show T₁ - δ ≤ T + c by linarith)
    (show T₁ - δ ≤ T + c' by linarith)) hn
  have e : T + c' - (T + c) = c' - c := by ring
  rw [e] at hlog ⊢
  generalize |log (T + c') - log (T + c) - (c' - c) * ((T + c)⁻¹ + (T + c')⁻¹) / 2| = L at *
  have hT0 : 0 < T₁ := by linarith
  have hε : 0 ≤ ε := by
    have : 0 ≤ 2 * ε * (T₁ * (T₁ - δ)) := le_trans (by positivity) hthr
    have := nonneg_of_mul_nonneg_left this (by positivity)
    linarith
  -- the cubic term is at most `2 * ε * T₁ * |c' - c|`
  have hd : |c' - c| ≤ (δ - c) + (δ - c') := abs_le.2 ⟨by linarith, by linarith⟩
  have hd2 : |c' - c| ^ 2 ≤ 4 * δ ^ 2 := by
    rw [sq_abs]; nlinarith
  have k₁ : n * (|c' - c| ^ 3 / (4 * (T₁ - δ))) ≤ 2 * ε * T₁ * |c' - c| := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have a₁ := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hn (abs_nonneg (c' - c)))
    have a₂ := mul_le_mul_of_nonneg_left hthr (abs_nonneg (c' - c))
    nlinarith
  have k₂ : T₁ * |c' - c| ≤ (T + δ) ^ 2 - (T + c) * (T + c') := by
    have a₁ := mul_le_mul_of_nonneg_left hd hT0.le
    nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₄),
      mul_nonneg (show 0 ≤ T - T₁ by linarith) (show 0 ≤ (δ - c) + (δ - c') by linarith),
      mul_nonneg (sub_nonneg.2 h₂) (show 0 ≤ δ + c' by linarith),
      mul_nonneg (sub_nonneg.2 h₄) (show 0 ≤ δ + c by linarith)]
  have k₃ := mul_le_mul_of_nonneg_left k₂ (show 0 ≤ 2 * ε by linarith)
  nlinarith

/-- The error guaranteed by three settings `T₁ < Tm < T₂`. -/
def threeRadius (δ ε T₁ Tm T₂ : ℝ) : ℝ :=
  ε * ((T₁ + δ) ^ 2 / ((Tm - T₁) * (T₂ - T₁)) + (Tm + δ) ^ 2 / ((Tm - T₁) * (T₂ - Tm)) +
    (T₂ + δ) ^ 2 / ((T₂ - T₁) * (T₂ - Tm)))

/-- **Three settings are enough.** Any design that contains three distinct settings guarantees
`threeRadius` under a shared offset, with no cap on the slope, once the reading error is above a
threshold of second order in `δ`. -/
theorem three_mem_offsetError (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hT₁ : δ < T₁) (h₁ : T₁ < Tm)
    (h₂ : Tm < T₂) (hthr : n * δ ^ 2 ≤ 2 * ε * (T₁ * (T₁ - δ))) (r₁ : T₁ ∈ Set.range x)
    (rm : Tm ∈ Set.range x) (r₂ : T₂ ∈ Set.range x) :
    threeRadius δ ε T₁ Tm T₂ ∈ offsetError n δ ε x := by
  rw [mem_offsetError_iff]
  intro D b b' c c' _ _ hc hc' hD
  obtain ⟨i₁, e₁⟩ := r₁
  obtain ⟨im, em⟩ := rm
  obtain ⟨i₂, e₂⟩ := r₂
  have f₁ := hD i₁
  have fm := hD im
  have f₂ := hD i₂
  rw [e₁] at f₁
  rw [em] at fm
  rw [e₂] at f₂
  have k₁ := run_cost_le hn hδ hT₁ hthr le_rfl hc hc'
  have km := run_cost_le hn hδ hT₁ hthr h₁.le hc hc'
  have k₂ := run_cost_le hn hδ hT₁ hthr (h₁.trans h₂).le hc hc'
  obtain ⟨c₁, -⟩ := abs_le.1 hc
  obtain ⟨c₃, -⟩ := abs_le.1 hc'
  have d₁ : 0 < Tm - T₁ := by linarith
  have d₂ : 0 < T₂ - Tm := by linarith
  have d₃ : 0 < T₂ - T₁ := by linarith
  -- one run contributes at most its cost to `D`
  have single : ∀ T, T₁ ≤ T →
      |reciprocalLaw n D b' (T + c') - reciprocalLaw n 0 b (T + c)| ≤ 2 * ε →
      (T + c) * (T + c') * (2 * ε + n * |log (T + c') - log (T + c) -
        ((T + c') - (T + c)) * ((T + c)⁻¹ + (T + c')⁻¹) / 2|) ≤ 2 * ε * (T + δ) ^ 2 →
      |(T + c) * (T + c') * (reciprocalLaw n D b' (T + c') - reciprocalLaw n 0 b (T + c) -
        n * (log (T + c') - log (T + c) -
          ((T + c') - (T + c)) * ((T + c)⁻¹ + (T + c')⁻¹) / 2))| ≤ 2 * ε * (T + δ) ^ 2 := by
    intro T hT hF hk
    have hp : 0 ≤ (T + c) * (T + c') := mul_nonneg (by linarith) (by linarith)
    rw [abs_mul, abs_of_nonneg hp]
    refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hp) hk
    rw [abs_mul, abs_of_nonneg hn]
    linarith
  have s₁ := single _ le_rfl f₁ k₁
  have sm := single _ h₁.le fm km
  have s₂ := single _ (h₁.trans h₂).le f₂ k₂
  have q : ∀ T, T₁ ≤ T → (T + c) * (T + c') * (reciprocalLaw n D b' (T + c') -
      reciprocalLaw n 0 b (T + c) - n * (log (T + c') - log (T + c) -
        ((T + c') - (T + c)) * ((T + c)⁻¹ + (T + c')⁻¹) / 2)) =
      D * ((T + c) * (T + c')) - b' * (T + c) + b * (T + c') +
        n * ((c' - c) * (2 * T + c + c') / 2) := by
    intro T hT
    have : T + c ≠ 0 := by linarith
    have : T + c' ≠ 0 := by linarith
    simp only [reciprocalLaw]
    field_simp
    ring
  rw [q _ le_rfl] at s₁
  rw [q _ h₁.le] at sm
  rw [q _ (h₁.trans h₂).le] at s₂
  have t₁ := div_le_div_of_nonneg_right (abs_le.1 s₁).2 (mul_pos d₁ d₃).le
  have tm := div_le_div_of_nonneg_right (abs_le.1 sm).1 (mul_pos d₁ d₂).le
  have t₂ := div_le_div_of_nonneg_right (abs_le.1 s₂).2 (mul_pos d₃ d₂).le
  have lag : D = (D * ((T₁ + c) * (T₁ + c')) - b' * (T₁ + c) + b * (T₁ + c') +
        n * ((c' - c) * (2 * T₁ + c + c') / 2)) / ((Tm - T₁) * (T₂ - T₁)) -
      (D * ((Tm + c) * (Tm + c')) - b' * (Tm + c) + b * (Tm + c') +
        n * ((c' - c) * (2 * Tm + c + c') / 2)) / ((Tm - T₁) * (T₂ - Tm)) +
      (D * ((T₂ + c) * (T₂ + c')) - b' * (T₂ + c) + b * (T₂ + c') +
        n * ((c' - c) * (2 * T₂ + c + c') / 2)) / ((T₂ - T₁) * (T₂ - Tm)) := by
    field_simp
    ring
  have e : 2 * threeRadius δ ε T₁ Tm T₂ =
      2 * ε * (T₁ + δ) ^ 2 / ((Tm - T₁) * (T₂ - T₁)) - -(2 * ε * (Tm + δ) ^ 2) /
        ((Tm - T₁) * (T₂ - Tm)) + 2 * ε * (T₂ + δ) ^ 2 / ((T₂ - T₁) * (T₂ - Tm)) := by
    rw [threeRadius]; ring
  rw [e]
  linarith

/-- The middle setting lies strictly between the ends. -/
theorem middleSetting_mem (hδ : 0 ≤ δ) (hT₁ : δ < T₁) (hT : T₁ < T₂) :
    middleSetting δ T₁ T₂ ∈ Set.Ioo T₁ T₂ := by
  have hs : 0 < T₁ + T₂ + 2 * δ := by linarith
  constructor
  · rw [middleSetting, lt_sub_iff_add_lt, lt_div_iff₀ hs]
    nlinarith
  · rw [middleSetting, sub_lt_iff_lt_add, div_lt_iff₀ hs]
    nlinarith

/-- At the middle setting the three-setting error is `offsetRadius`. -/
theorem threeRadius_middle (hδ : 0 ≤ δ) (hT₁ : δ < T₁) (hT : T₁ < T₂) :
    threeRadius δ ε T₁ (middleSetting δ T₁ T₂) T₂ = offsetRadius δ ε T₁ T₂ := by
  obtain ⟨u, rfl⟩ : ∃ u, T₁ = u - δ := ⟨T₁ + δ, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, T₂ = v - δ := ⟨T₂ + δ, by ring⟩
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have hd : 0 < v - u := by linarith
  have e : middleSetting δ (u - δ) (v - δ) = 2 * u * v / (u + v) - δ := by
    rw [middleSetting]; ring_nf
  have e₁ : 2 * u * v / (u + v) - δ - (u - δ) = u * (v - u) / (u + v) := by field_simp; ring
  have e₂ : v - δ - (2 * u * v / (u + v) - δ) = v * (v - u) / (u + v) := by field_simp; ring
  have e₃ : v - δ - (u - δ) = v - u := by ring
  rw [e, threeRadius, offsetRadius, e₁, e₂, e₃]
  simp only [sub_add_cancel]
  have e₄ : u - δ + (v - δ) + 2 * δ = u + v := by ring
  rw [e₄]
  field_simp
  ring

/-- **Exact least error under a shared offset.** With one unknown offset of size at most `δ` in all
settings and no upper bound on the slope, the two ends of the window and `middleSetting` attain the
least worst-case error over all finite designs in `[T₁, T₂]` and all estimators. -/
theorem isLeast_offsetDesignError (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁)
    (hT : T₁ < T₂) (hthr : n * δ ^ 2 ≤ 2 * ε * (T₁ * (T₁ - δ))) :
    offsetRadius δ ε T₁ T₂ ∈ offsetError n δ ε ![T₁, middleSetting δ T₁ T₂, T₂] ∧
      IsLeast {B | ∃ (m : ℕ) (x : Fin m → ℝ), (∀ i, x i ∈ Set.Icc T₁ T₂) ∧
        B ∈ offsetError n δ ε x} (offsetRadius δ ε T₁ T₂) := by
  obtain ⟨h₁, h₂⟩ := middleSetting_mem hδ.le hT₁ hT
  have hmem : offsetRadius δ ε T₁ T₂ ∈ offsetError n δ ε ![T₁, middleSetting δ T₁ T₂, T₂] := by
    rw [← threeRadius_middle hδ.le hT₁ hT]
    exact three_mem_offsetError hn hδ.le hT₁ h₁ h₂ hthr ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
  refine ⟨hmem, ⟨3, _, ?_, hmem⟩, ?_⟩
  · simp [Fin.forall_fin_succ, hT.le, h₁.le, h₂.le]
  · rintro B ⟨m, x, hx, hB⟩
    exact offsetRadius_le hn hδ hε hT₁ hT hx hB

/-- Smaller reading errors can only help. -/
theorem offsetError_anti {ε' : ℝ} (h : ε ≤ ε') : offsetError n δ ε' x ⊆ offsetError n δ ε x :=
  recoveryError_mono fun _ _ ⟨hb, c, hc, hz⟩ => ⟨hb, c, hc, fun i => (hz i).trans h⟩

/-- For any reading error the same three settings guarantee the value with `ε` raised to the
threshold `n * δ ^ 2 / (2 * (T₁ * (T₁ - δ)))`. -/
theorem offsetRadius_max_mem (hn : 0 ≤ n) (hδ : 0 < δ) (hε : 0 ≤ ε) (hT₁ : δ < T₁) (hT : T₁ < T₂) :
    offsetRadius δ (max ε (n * δ ^ 2 / (2 * (T₁ * (T₁ - δ))))) T₁ T₂ ∈
      offsetError n δ ε ![T₁, middleSetting δ T₁ T₂, T₂] := by
  refine offsetError_anti (le_max_left _ _)
    (isLeast_offsetDesignError hn hδ (hε.trans (le_max_left _ _)) hT₁ hT ?_).1
  have hp : 0 < T₁ * (T₁ - δ) := mul_pos (by linarith) (by linarith)
  have := (div_le_iff₀ (show 0 < 2 * (T₁ * (T₁ - δ)) by linarith)).1
    (le_max_right ε (n * δ ^ 2 / (2 * (T₁ * (T₁ - δ)))))
  linarith

end

end FormalChem.Foundations.SharedOffsetRecovery
