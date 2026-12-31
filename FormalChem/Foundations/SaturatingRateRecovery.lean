module

public import FormalChem.Foundations.ConfusableSettings
public import Mathlib.Analysis.Real.Sqrt

/-!
# Recovering a saturating rate law from readings with bounded error

The rate law is `v = V * s / (K + s)` with `V > 0` and `0 < K ≤ C`. Rates are read at finitely many
settings `s ∈ [p, q]`, `0 < p < q`, and the estimator is an arbitrary function of the readings.

**Relative error.** A reading lies between `α * v` and `β * v`; put `R = β / α`.
* `isLeast_logScaleError`, `isLeast_halfPointError`: the exact least errors for `log V` and for `K`
  over all finite designs in `[p, q]`. Both are set by `halfPointFloor`, the least `K` that can be
  confused with `K = C`. `scaleFactor_eq_min` and `halfPointGap_eq_min` give explicit forms.
* The settings `p` and `q` alone attain them, because the comparison of two rate laws is affine in
  `s` (`endsConfuse_rate`).
* `relativeRateError_eq_empty`: without a cap on `K` nothing is guaranteed.

**Absolute error.** A reading is within `δ` of `v`.
* `isLeast_scaleError_two`, `isLeast_scaleDesignError`: the exact least error for `V` itself, for
  two settings and over all finite designs. The best design has two settings, `q` and
  `max p (bestLow C q)`.
* `interior_setting_helps_iff`: an interior setting beats `p` exactly when `p < bestLow C q`.
* `isLeast_halfPointError_absolute`: the readings say nothing about `K`.

## Provenance
The affine comparison is the classical linearization `s / v = K / V + s / V` (Hanes; Woolf;
Lineweaver and Burk). Placing one low and one high concentration is standard advice, and optimal
designs for this law under statistical error models are classical; `bestLow C q` is of the kind that
arises there. The statements here concern deterministic error bounds and arbitrary estimators.

## Physical Scope
- Real numbers; clients supply units. `V`, `K` and all settings are positive.
- The rate law itself is assumed exact; only its readings are uncertain.
-/

@[expose] public section

namespace FormalChem.Foundations.SaturatingRateRecovery

open Set IntervalReadingRecovery ConfusableSettings

noncomputable section

variable {ι : Type*} {α β δ R C p q m s B : ℝ}

/-- The rate at setting `s` for the state `θ = (V, K)`. -/
def velocity (θ : ℝ × ℝ) (s : ℝ) : ℝ := θ.1 * s / (θ.2 + s)

/-- States with positive limiting rate and positive half-saturation setting in `K`. -/
def rateStates (K : Set ℝ) : Set (ℝ × ℝ) := {θ | 0 < θ.1 ∧ 0 < θ.2 ∧ θ.2 ∈ K}

theorem velocity_pos {K : Set ℝ} {θ : ℝ × ℝ} (hθ : θ ∈ rateStates K) (hs : 0 < s) :
    0 < velocity θ s :=
  div_pos (mul_pos hθ.1 hs) (add_pos hθ.2.1 hs)

/-! ### Relative error -/

/-- Comparing two rate laws at a positive setting, with denominators cleared. -/
theorem scaled_velocity_le_iff {θ θ' : ℝ × ℝ} (hθ : 0 < θ.2) (hθ' : 0 < θ'.2) (hs : 0 < s) :
    α * velocity θ s ≤ β * velocity θ' s ↔
      α * (θ.1 * (θ'.2 + s)) ≤ β * (θ'.1 * (θ.2 + s)) := by
  rw [velocity, velocity, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (add_pos hθ hs) (add_pos hθ' hs),
    show α * (θ.1 * s) * (θ'.2 + s) = α * (θ.1 * (θ'.2 + s)) * s by ring,
    show β * (θ'.1 * s) * (θ.2 + s) = β * (θ'.1 * (θ.2 + s)) * s by ring]
  exact ⟨fun h => le_of_mul_le_mul_right h hs, fun h => mul_le_mul_of_nonneg_right h hs.le⟩

/-- **Two rate laws confusable at two settings are confusable in between.** -/
theorem endsConfuse_rate {K : Set ℝ} (hp : 0 < p) :
    EndsConfuse (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s) (rateStates K) p q :=
  endsConfuse_of_affine (fun θ θ' => α * (θ.1 * θ'.2) - β * (θ'.1 * θ.2))
    (fun θ θ' => α * θ.1 - β * θ'.1) fun θ hθ θ' hθ' s hs => by
      rw [scaled_velocity_le_iff hθ.2.1 hθ'.2.1 (hp.trans_le hs.1)]
      constructor <;> intro h <;> linarith

theorem mem_confusable_rate {θ θ' : ℝ × ℝ} (hα : 0 < α) (hθ : 0 < θ.2) (hθ' : 0 < θ'.2)
    (hs : 0 < s) :
    s ∈ confusable (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s) θ θ' ↔
      θ.1 * (θ'.2 + s) ≤ β / α * (θ'.1 * (θ.2 + s)) ∧
        θ'.1 * (θ.2 + s) ≤ β / α * (θ.1 * (θ'.2 + s)) := by
  rw [← mul_le_mul_iff_ratio hα, ← mul_le_mul_iff_ratio hα, ← scaled_velocity_le_iff hθ hθ' hs,
    ← scaled_velocity_le_iff hθ' hθ hs]
  rfl

/-- The unconstrained form of `halfPointFloor`; it can be negative. -/
def rawFloor (R C p q : ℝ) : ℝ :=
  R ^ 2 * (C + q) * (q - p) / ((R ^ 2 - 1) * (C + q) + (q - p)) - q

/-- The least half-saturation setting that readings at `p` and `q` can confuse with the cap `C`. -/
def halfPointFloor (R C p q : ℝ) : ℝ := max 0 (rawFloor R C p q)

section Relative

variable {V K V' K' : ℝ}

theorem floor_den_pos (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    0 < (R ^ 2 - 1) * (C + q) + (q - p) := by
  have := mul_nonneg (sub_nonneg.2 (one_le_pow₀ hR (n := 2))) (show 0 ≤ C + q by linarith)
  linarith

theorem halfPointFloor_le (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    halfPointFloor R C p q ≤ C := by
  refine max_le hC.le ?_
  rw [rawFloor, sub_le_iff_le_add, div_le_iff₀ (floor_den_pos hR hC hp hpq)]
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.2 (one_le_pow₀ hR (n := 2)))
    (show 0 ≤ C + q by linarith)) (show 0 ≤ C + p by linarith)
  linarith

theorem scale_upper (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hV : 0 < V)
    (hV' : 0 < V') (hK : 0 < K) (hK'C : K' ≤ C)
    (h₁ : V' * (K + q) ≤ R * (V * (K' + q))) (h₂ : V * (K' + p) ≤ R * (V' * (K + p))) :
    V' * (halfPointFloor R C p q + q) ≤ R * (C + q) * V := by
  have hR₀ : 0 < R := by linarith
  have hT := sub_nonneg.2 (one_le_pow₀ hR (n := 2))
  rcases max_choice 0 (rawFloor R C p q) with h | h <;> rw [halfPointFloor, h]
  · have h₃ := mul_nonneg hV'.le hK.le
    have h₄ := mul_nonneg (mul_pos hR₀ hV).le (sub_nonneg.2 hK'C)
    linarith
  · have key : V' * (R * (q - p)) ≤ V * ((R ^ 2 - 1) * (C + q) + (q - p)) := by
      have h₃ := mul_le_mul_of_nonneg_left h₁ hR₀.le
      have h₄ := mul_nonneg (mul_nonneg hT hV.le) (sub_nonneg.2 hK'C)
      linarith
    rw [rawFloor, sub_add_cancel, ← mul_div_assoc, div_le_iff₀ (floor_den_pos hR hC hp hpq)]
    have h₃ := mul_le_mul_of_nonneg_right key (show 0 ≤ R * (C + q) by positivity)
    linarith

theorem halfPoint_upper (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hV : 0 < V)
    (hV' : 0 < V') (hK : 0 < K) (hK' : 0 < K') (hK'C : K' ≤ C)
    (h₁ : V' * (K + q) ≤ R * (V * (K' + q))) (h₂ : V * (K' + p) ≤ R * (V' * (K + p))) :
    K' - K ≤ C - halfPointFloor R C p q := by
  have hR₀ : 0 < R := by linarith
  have hT := sub_nonneg.2 (one_le_pow₀ hR (n := 2))
  have hq : 0 < q := hp.trans hpq
  rcases max_choice 0 (rawFloor R C p q) with h | h <;> rw [halfPointFloor, h]
  · linarith
  · have h₃ : (K + q) * (K' + p) ≤ R ^ 2 * ((K' + q) * (K + p)) := by
      have := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      refine le_of_mul_le_mul_left (?_ : V * V' * _ ≤ V * V' * _) (mul_pos hV hV')
      linarith
    have h₄ := mul_nonneg (mul_nonneg hT (sub_nonneg.2 hK'C)) (add_pos hK hp).le
    have h₅ := mul_nonneg (mul_nonneg hT (show 0 ≤ C + q by linarith)) (sub_nonneg.2 hK'C)
    have h₆ : rawFloor R C p q ≤ C - (K' - K) := by
      rw [rawFloor, sub_le_iff_le_add, div_le_iff₀ (floor_den_pos hR hC hp hpq)]
      linarith
    linarith

/-- Every half-saturation setting above the floor is confusable with the cap `C`, at the largest
ratio of limiting rates that the reading at `q` allows. -/
theorem witness_compatible (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hK : 0 < K)
    (hKC : K ≤ C) (hfl : halfPointFloor R C p q ≤ K) :
    (C + p ≤ R * (R * (C + q) / (K + q) * (K + p)) ∧
        R * (C + q) / (K + q) * (K + p) ≤ R * (C + p)) ∧
      C + q ≤ R * (R * (C + q) / (K + q) * (K + q)) ∧
        R * (C + q) / (K + q) * (K + q) ≤ R * (C + q) := by
  have hq : 0 < q := hp.trans hpq
  have hR₀ : 0 < R := by linarith
  have hKq : 0 < K + q := by linarith
  have hT := one_le_pow₀ hR (n := 2)
  have h₁ : R ^ 2 * (C + q) * (q - p) ≤ (K + q) * ((R ^ 2 - 1) * (C + q) + (q - p)) := by
    have := (le_max_right 0 (rawFloor R C p q)).trans hfl
    rwa [rawFloor, sub_le_iff_le_add, div_le_iff₀ (floor_den_pos hR hC hp hpq)] at this
  rw [div_mul_cancel₀ _ hKq.ne', div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hKq,
    div_le_iff₀ hKq]
  refine ⟨⟨by linarith, ?_⟩, ?_, le_rfl⟩
  · have h₂ := mul_nonneg hR₀.le (mul_nonneg (sub_nonneg.2 hpq.le) (sub_nonneg.2 hKC))
    linarith
  · have h₂ := mul_nonneg (sub_nonneg.2 hT) (show 0 ≤ C + q by linarith)
    linarith

/-- An affine bound valid at all admissible points above `L` holds at `L`. -/
theorem le_of_forall_admissible {L a E r : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hLC : L ≤ C)
    (hE : 0 ≤ E) (h : ∀ k, 0 < k → k ≤ C → L ≤ k → a ≤ E * (k + r)) : a ≤ E * (L + r) := by
  by_contra! hcon
  have hE' : 0 < E + 1 := by linarith
  have hg : 0 < (a - E * (L + r)) / (E + 1) := div_pos (by linarith) hE'
  obtain ⟨k, hk⟩ : ∃ k, k = min C (L + (a - E * (L + r)) / (E + 1)) := ⟨_, rfl⟩
  have h₁ : L ≤ k := hk ▸ le_min hLC (by linarith)
  have h₂ : 0 < k := hk ▸ lt_min hC (by linarith)
  have h₃ := h k h₂ (hk ▸ min_le_left _ _) h₁
  have h₄ : k ≤ L + (a - E * (L + r)) / (E + 1) := hk ▸ min_le_right _ _
  have h₅ : (k - L) * (E + 1) ≤ a - E * (L + r) := by
    rw [← le_div_iff₀ hE']
    linarith
  have h₆ : k = L := le_antisymm (by linarith) h₁
  rw [h₆] at h₃
  linarith

/-- The readings at `p` and `q` in the form used by the bounds. -/
theorem mem_twoSettingError_iff (hα : 0 < α) (hαβ : α ≤ β) (hp : 0 < p) (hq : 0 < q)
    {τ : ℝ × ℝ → ℝ} :
    B ∈ recoveryError (BandReading (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s)
        (rateStates (Iic C)) ![p, q]) τ ↔
      ∀ θ ∈ rateStates (Iic C), ∀ θ' ∈ rateStates (Iic C),
        (θ.1 * (θ'.2 + p) ≤ β / α * (θ'.1 * (θ.2 + p)) ∧
          θ'.1 * (θ.2 + p) ≤ β / α * (θ.1 * (θ'.2 + p))) →
        (θ.1 * (θ'.2 + q) ≤ β / α * (θ'.1 * (θ.2 + q)) ∧
          θ'.1 * (θ.2 + q) ≤ β / α * (θ.1 * (θ'.2 + q))) → τ θ' - τ θ ≤ 2 * B := by
  have hx : ∀ i, 0 < (![p, q] : Fin 2 → ℝ) i := by simp [Fin.forall_fin_two, hp, hq]
  rw [mem_bandError_iff fun θ hθ i =>
    mul_le_mul_of_nonneg_right hαβ (velocity_pos hθ (hx i)).le]
  refine forall₂_congr fun θ hθ => forall₂_congr fun θ' hθ' => ?_
  rw [Fin.forall_fin_two, ← mem_confusable_rate hα hθ.2.1 hθ'.2.1 hp,
    ← mem_confusable_rate hα hθ.2.1 hθ'.2.1 hq, and_imp]
  rfl

/-- **Exact least relative error of the limiting rate for the settings `p` and `q`.** -/
theorem isLeast_logScaleError_two (hα : 0 < α) (hαβ : α ≤ β) (hC : 0 < C) (hp : 0 < p)
    (hpq : p < q) :
    IsLeast (recoveryError (BandReading (fun θ s => α * velocity θ s)
        (fun θ s => β * velocity θ s) (rateStates (Iic C)) ![p, q]) fun θ => Real.log θ.1)
      (Real.log (β / α * (C + q) / (halfPointFloor (β / α) C p q + q)) / 2) := by
  have hR : 1 ≤ β / α := (one_le_div hα).2 hαβ
  have hR₀ : 0 < β / α := by linarith
  have hq : 0 < q := hp.trans hpq
  have hL : 0 ≤ halfPointFloor (β / α) C p q := le_max_left _ _
  have hLq : 0 < halfPointFloor (β / α) C p q + q := by linarith
  have hW : 0 < β / α * (C + q) / (halfPointFloor (β / α) C p q + q) := by positivity
  constructor
  · rw [mem_twoSettingError_iff hα hαβ hp hq]
    rintro θ ⟨hV, hK, -⟩ θ' ⟨hV', -, hK'C⟩ h₁ h₂
    have h := scale_upper hR hC hp hpq hV hV' hK hK'C h₂.2 h₁.1
    rw [← le_div_iff₀ hLq, mul_div_right_comm] at h
    have h₃ := Real.log_le_log hV' h
    rw [Real.log_mul hW.ne' hV.ne'] at h₃
    linarith
  · intro B hB
    rw [mem_twoSettingError_iff hα hαβ hp hq] at hB
    have h := le_of_forall_admissible (a := β / α * (C + q)) (E := Real.exp (2 * B)) (r := q) hC hL
      (halfPointFloor_le hR hC hp hpq) (Real.exp_pos _).le fun k hk hkC hfl => by
        have hkq : 0 < k + q := by linarith
        have hW' : 0 < β / α * (C + q) / (k + q) := by positivity
        obtain ⟨h₁, h₂⟩ := witness_compatible hR hC hp hpq hk hkC hfl
        have h₃ := hB (1, k) ⟨one_pos, hk, hkC⟩ (β / α * (C + q) / (k + q), C) ⟨hW', hC, le_rfl⟩
          (by simpa using h₁) (by simpa using h₂)
        simp only [Real.log_one, sub_zero] at h₃
        rwa [Real.log_le_iff_le_exp hW', div_le_iff₀ hkq] at h₃
    rw [← div_le_iff₀ hLq, ← Real.log_le_iff_le_exp hW] at h
    linarith

/-- **Exact least error of the half-saturation setting for the settings `p` and `q`.** -/
theorem isLeast_halfPointError_two (hα : 0 < α) (hαβ : α ≤ β) (hC : 0 < C) (hp : 0 < p)
    (hpq : p < q) :
    IsLeast (recoveryError (BandReading (fun θ s => α * velocity θ s)
        (fun θ s => β * velocity θ s) (rateStates (Iic C)) ![p, q]) Prod.snd)
      ((C - halfPointFloor (β / α) C p q) / 2) := by
  have hR : 1 ≤ β / α := (one_le_div hα).2 hαβ
  have hR₀ : 0 < β / α := by linarith
  have hq : 0 < q := hp.trans hpq
  constructor
  · rw [mem_twoSettingError_iff hα hαβ hp hq]
    rintro θ ⟨hV, hK, -⟩ θ' ⟨hV', hK', hK'C⟩ h₁ h₂
    linarith [halfPoint_upper hR hC hp hpq hV hV' hK hK' hK'C h₂.2 h₁.1]
  · intro B hB
    rw [mem_twoSettingError_iff hα hαβ hp hq] at hB
    have h := le_of_forall_admissible (a := C - 2 * B) (E := 1) (r := 0) hC (le_max_left _ _)
      (halfPointFloor_le hR hC hp hpq) zero_le_one fun k hk hkC hfl => by
        have hkq : 0 < k + q := by linarith
        have hW' : 0 < β / α * (C + q) / (k + q) := by positivity
        obtain ⟨h₁, h₂⟩ := witness_compatible hR hC hp hpq hk hkC hfl
        have h₃ := hB (1, k) ⟨one_pos, hk, hkC⟩ (β / α * (C + q) / (k + q), C) ⟨hW', hC, le_rfl⟩
          (by simpa using h₁) (by simpa using h₂)
        simp only at h₃
        linarith
    change C - 2 * B ≤ 1 * (halfPointFloor (β / α) C p q + 0) at h
    linarith

/-- All settings in `[p, q]` together do no better than `p` and `q`, for any target. -/
theorem rateDesignError_eq_ends {K : Set ℝ} (hαβ : α ≤ β) (hp : 0 < p) (hpq : p < q)
    (τ : ℝ × ℝ → ℝ) :
    designError (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s) (rateStates K)
        (Icc p q) τ =
      recoveryError (BandReading (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s)
        (rateStates K) ![p, q]) τ :=
  designError_eq_ends hpq.le (fun _ hθ _ hs => mul_le_mul_of_nonneg_right hαβ
    (velocity_pos hθ (hp.trans_le hs.1)).le) (endsConfuse_rate hp)

/-- **Exact least relative error of the limiting rate** over all finite designs in `[p, q]` and all
estimators, for readings with bounded relative error. -/
theorem isLeast_logScaleError (hα : 0 < α) (hαβ : α ≤ β) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    IsLeast (designError (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s)
        (rateStates (Iic C)) (Icc p q) fun θ => Real.log θ.1)
      (Real.log (β / α * (C + q) / (halfPointFloor (β / α) C p q + q)) / 2) := by
  rw [rateDesignError_eq_ends hαβ hp hpq]
  exact isLeast_logScaleError_two hα hαβ hC hp hpq

/-- **Exact least error of the half-saturation setting** over all finite designs in `[p, q]` and all
estimators, for readings with bounded relative error. -/
theorem isLeast_halfPointError (hα : 0 < α) (hαβ : α ≤ β) (hC : 0 < C) (hp : 0 < p)
    (hpq : p < q) :
    IsLeast (designError (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s)
        (rateStates (Iic C)) (Icc p q) Prod.snd) ((C - halfPointFloor (β / α) C p q) / 2) := by
  rw [rateDesignError_eq_ends hαβ hp hpq]
  exact isLeast_halfPointError_two hα hαβ hC hp hpq

/-- The factor in `isLeast_logScaleError`: the first term is what the setting `q` alone leaves
open, the second what the two settings leave open together. -/
theorem scaleFactor_eq_min (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    R * (C + q) / (halfPointFloor R C p q + q) =
      min (R * (C + q) / q) (((R ^ 2 - 1) * (C + q) + (q - p)) / (R * (q - p))) := by
  have hR₀ : 0 < R := by linarith
  have hq : 0 < q := hp.trans hpq
  have hu : 0 < q - p := sub_pos.2 hpq
  have hCq : 0 < C + q := by linarith
  have hD := floor_den_pos hR hC hp hpq
  have hN : 0 ≤ R * (C + q) := by positivity
  have hf : R * (C + q) / (rawFloor R C p q + q) =
      ((R ^ 2 - 1) * (C + q) + (q - p)) / (R * (q - p)) := by
    rw [rawFloor, sub_add_cancel, div_div_eq_mul_div, div_eq_div_iff (by positivity)
      (by positivity)]
    ring
  have hpos : 0 < rawFloor R C p q + q := by
    rw [rawFloor, sub_add_cancel]
    positivity
  rw [← hf]
  rcases le_total 0 (rawFloor R C p q) with h | h
  · rw [halfPointFloor, max_eq_right h, min_eq_right]
    exact div_le_div_of_nonneg_left hN hq (by linarith)
  · rw [halfPointFloor, max_eq_left h, zero_add, min_eq_left]
    exact div_le_div_of_nonneg_left hN hpos (by linarith)

/-- The gap in `isLeast_halfPointError`: the cap, or what the two settings leave open. -/
theorem halfPointGap_eq_min (hR : 1 ≤ R) (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    C - halfPointFloor R C p q =
      min C ((R ^ 2 - 1) * (C + p) * (C + q) / ((R ^ 2 - 1) * (C + q) + (q - p))) := by
  have hD := floor_den_pos hR hC hp hpq
  have hf : C - rawFloor R C p q =
      (R ^ 2 - 1) * (C + p) * (C + q) / ((R ^ 2 - 1) * (C + q) + (q - p)) := by
    rw [eq_div_iff hD.ne', rawFloor]
    have := div_mul_cancel₀ (R ^ 2 * (C + q) * (q - p)) hD.ne'
    linear_combination -this
  rw [← hf]
  rcases le_total 0 (rawFloor R C p q) with h | h
  · rw [halfPointFloor, max_eq_right h, min_eq_right (by linarith)]
  · rw [halfPointFloor, max_eq_left h, sub_zero, min_eq_left (by linarith)]

/-- **Without a cap on the half-saturation setting nothing is guaranteed.** States `(V, K)` and
`(c * V, c * K)` with `K` large agree within any positive relative error at all settings used. The
target may be any function that is unbounded along such rays. -/
theorem relativeRateError_eq_empty [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hα : 0 < α)
    (hαβ : α < β) {τ : ℝ × ℝ → ℝ}
    (hτ : ∀ K, 0 < K → ∀ M, ∃ c, 1 ≤ c ∧ M < τ (c, c * K) - τ (1, K)) :
    recoveryError (BandReading (fun θ s => α * velocity θ s) (fun θ s => β * velocity θ s)
      (rateStates univ) x) τ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun B hB => ?_
  rw [mem_bandError_iff fun θ hθ i =>
    mul_le_mul_of_nonneg_right hαβ.le (velocity_pos hθ (hx i)).le] at hB
  have hR : 0 < β / α - 1 := sub_pos.2 ((one_lt_div hα).2 hαβ)
  obtain ⟨X, hX⟩ := (finite_range x).bddAbove
  have hK : 0 < |X| / (β / α - 1) + 1 := by positivity
  have hKX : |X| ≤ (β / α - 1) * (|X| / (β / α - 1) + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hR.ne']
    linarith
  set K := |X| / (β / α - 1) + 1
  obtain ⟨c, hc, hlt⟩ := hτ K hK (2 * B)
  have hc₀ : 0 < c := by linarith
  refine (hB (1, K) ⟨one_pos, hK, mem_univ _⟩ (c, c * K) ⟨hc₀, mul_pos hc₀ hK, mem_univ _⟩
    fun i => ?_).not_gt hlt
  rw [mem_confusable_rate hα hK (mul_pos hc₀ hK) (hx i)]
  have h₁ : x i ≤ (β / α - 1) * K := ((hX ⟨i, rfl⟩).trans (le_abs_self X)).trans hKX
  have h₂ := mul_nonneg (sub_nonneg.2 hc) (hx i).le
  have h₃ := mul_nonneg hR.le (mul_pos hc₀ (add_pos hK (hx i))).le
  have h₄ := mul_le_mul_of_nonneg_left h₁ hc₀.le
  have h₅ := mul_nonneg hR.le (hx i).le
  constructor
  · simp only
    linarith
  · simp only
    linarith

end Relative

/-! ### Absolute error -/

/-- Half the largest difference in `V` left open, per unit reading error, by the settings
`m < q`. -/
def scaleRadius (C q m : ℝ) : ℝ := ((C + q) ^ 2 / q + (C + m) ^ 2 / m) / (q - m)

/-- The best partner of the largest setting `q`, if all smaller settings are allowed. -/
def bestLow (C q : ℝ) : ℝ := C * q / (C + √2 * (C + q))

section Absolute

variable {V K V' K' : ℝ}

theorem scaleRadius_mul (hm : 0 < m) (hmq : m < q) :
    scaleRadius C q m * (q - m) = C ^ 2 / q + C ^ 2 / m + 4 * C + q + m := by
  have hq : 0 < q := hm.trans hmq
  rw [scaleRadius, div_mul_cancel₀ _ (sub_pos.2 hmq).ne']
  field_simp
  ring

theorem one_le_scaleRadius (hC : 0 < C) (hm : 0 < m) (hmq : m < q) : 1 ≤ scaleRadius C q m := by
  have hq : 0 < q := hm.trans hmq
  refine le_of_mul_le_mul_right (?_ : 1 * (q - m) ≤ _) (sub_pos.2 hmq)
  rw [scaleRadius_mul hm hmq]
  have h₁ : 0 < C ^ 2 / q := by positivity
  have h₂ : 0 < C ^ 2 / m := by positivity
  linarith

theorem scale_upper_absolute (hm : 0 < m) (hmq : m < q) (hδ : 0 ≤ δ) (hK : 0 < K) (hK' : 0 < K')
    (hKC : K ≤ C) (hK'C : K' ≤ C) (h₁ : V' * q / (K' + q) - V * q / (K + q) ≤ 2 * δ)
    (h₂ : V * m / (K + m) - V' * m / (K' + m) ≤ 2 * δ) :
    V' - V ≤ 2 * (δ * scaleRadius C q m) := by
  have hq : 0 < q := hm.trans hmq
  have hid : (V' - V) * (q - m) =
      (V' * q / (K' + q) - V * q / (K + q)) * ((K + q) * (K' + q) / q) +
        (V * m / (K + m) - V' * m / (K' + m)) * ((K + m) * (K' + m) / m) := by
    field_simp
    ring
  have hb : ∀ s, 0 < s → (K + s) * (K' + s) / s ≤ (C + s) ^ 2 / s := fun s hs => by
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by linarith)
      (by linarith)) hs.le
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (K + q) * (K' + q) / q by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (K + m) * (K' + m) / m by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (hb q hq) (show 0 ≤ 2 * δ by linarith)
  have h₆ := mul_le_mul_of_nonneg_left (hb m hm) (show 0 ≤ 2 * δ by linarith)
  refine le_of_mul_le_mul_right (?_ : _ ≤ _ * (q - m)) (sub_pos.2 hmq)
  have h₇ : scaleRadius C q m * (q - m) = (C + q) ^ 2 / q + (C + m) ^ 2 / m := by
    rw [scaleRadius, div_mul_cancel₀ _ (sub_pos.2 hmq).ne']
  rw [show 2 * (δ * scaleRadius C q m) * (q - m) = 2 * δ * (scaleRadius C q m * (q - m)) by ring,
    h₇]
  linarith

/-- Two rate laws at least `k / C` of `2 * δ * scaleRadius C q m` apart in `V`, whose rates differ
by at most `2 * δ` at every `s ≤ q` with the stated sign condition. -/
theorem absolute_witness {k : ℝ} (hC : 0 < C) (hm : 0 < m) (hmq : m < q) (hδ : 0 < δ) (hk : 0 < k)
    (hkC : k < C) :
    ∃ V, 0 < V ∧ ∀ s, 0 < s → s ≤ q →
      0 ≤ (s - m) * ((1 + scaleRadius C q m) * s - C ^ 2 / m) →
      |(V + 2 * δ * (k / C) * scaleRadius C q m) * s / (C + s) - V * s / (k + s)| ≤ 2 * δ := by
  have hq : 0 < q := hm.trans hmq
  have hΦ := scaleRadius_mul (C := C) hm hmq
  have hΦ₁ := one_le_scaleRadius hC hm hmq
  have ha : C ^ 2 / q * q = C ^ 2 := div_mul_cancel₀ _ hq.ne'
  have hb : C ^ 2 / m * m = C ^ 2 := div_mul_cancel₀ _ hm.ne'
  have ha₀ : 0 < C ^ 2 / q := by positivity
  have hb₀ : 0 < C ^ 2 / m := by positivity
  have hr : 0 < k / C := by positivity
  have hrC : k / C * C = k := div_mul_cancel₀ _ hC.ne'
  have hr₁ : k / C ≤ 1 := (div_le_one hC).2 hkC.le
  set Φ := scaleRadius C q m
  set a := C ^ 2 / q
  set b := C ^ 2 / m
  set r := k / C
  have hL : 0 < Φ * m + (b + 2 * C + m) + Φ * k := by positivity
  refine ⟨2 * δ * r * (Φ * m + (b + 2 * C + m) + Φ * k) / (C - k),
    div_pos (by positivity) (by linarith), fun s hs hsq hsm => ?_⟩
  have hV := div_mul_cancel₀ (2 * δ * r * (Φ * m + (b + 2 * C + m) + Φ * k))
    (sub_pos.2 hkC).ne'
  set V := 2 * δ * r * (Φ * m + (b + 2 * C + m) + Φ * k) / (C - k)
  have hCs : 0 < C + s := by linarith
  have hks : 0 < k + s := by linarith
  have e : (V + 2 * δ * r * Φ) * s * (k + s) - (C + s) * (V * s) =
      2 * δ * (r * (s * (Φ * s - (Φ * m + (b + 2 * C + m))))) := by
    linear_combination (-s) * hV
  -- the two extremal quadratics
  have h₁ : s * (Φ * s - (Φ * m + (b + 2 * C + m))) ≤ (C + s) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.2 hsq)
      (add_nonneg ha₀.le (mul_nonneg (sub_nonneg.2 hΦ₁) hs.le))
    have h' : (C + s) ^ 2 - s * (Φ * s - (Φ * m + (b + 2 * C + m))) =
        (q - s) * (a + (Φ - 1) * s) := by
      linear_combination (-s) * hΦ - ha
    linarith
  have h₂ : -(s * (Φ * s - (Φ * m + (b + 2 * C + m)))) ≤ (C + s) ^ 2 := by
    have h' : (C + s) ^ 2 + s * (Φ * s - (Φ * m + (b + 2 * C + m))) =
        (s - m) * ((1 + Φ) * s - b) := by
      linear_combination -hb
    linarith
  have h₃ : r * (C + s) ^ 2 ≤ (C + s) * (k + s) := by
    have h := mul_nonneg hCs.le (mul_nonneg (sub_nonneg.2 hr₁) hs.le)
    have h' : (C + s) * (k + s) - r * (C + s) ^ 2 = (C + s) * ((1 - r) * s) := by
      linear_combination (-(C + s)) * hrC
    linarith
  have h₄ := mul_le_mul_of_nonneg_left h₁ hr.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₆ := mul_le_mul_of_nonneg_left (h₄.trans h₃) (show 0 ≤ 2 * δ by linarith)
  have h₇ := mul_le_mul_of_nonneg_left (h₅.trans h₃) (show 0 ≤ 2 * δ by linarith)
  rw [div_sub_div _ _ hCs.ne' hks.ne', e, abs_le, le_div_iff₀ (mul_pos hCs hks),
    div_le_iff₀ (mul_pos hCs hks)]
  constructor <;> linarith

theorem mem_absoluteError_iff {K : Set ℝ} {x : ι → ℝ} (hδ : 0 ≤ δ) {τ : ℝ × ℝ → ℝ} :
    B ∈ recoveryError (BandReading (fun θ s => velocity θ s - δ) (fun θ s => velocity θ s + δ)
        (rateStates K) x) τ ↔ ∀ θ ∈ rateStates K, ∀ θ' ∈ rateStates K,
      (∀ i, |velocity θ' (x i) - velocity θ (x i)| ≤ 2 * δ) → τ θ' - τ θ ≤ 2 * B := by
  rw [mem_bandError_iff fun θ _ i => by linarith]
  refine forall₂_congr fun θ _ => forall₂_congr fun θ' _ => imp_congr_left ?_
  refine forall_congr' fun i => ?_
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

/-- No design whose settings satisfy the sign condition beats the settings `m` and `q`. -/
theorem le_of_mem_absoluteError {x : ι → ℝ} (hC : 0 < C) (hm : 0 < m) (hmq : m < q) (hδ : 0 ≤ δ)
    (hx : ∀ i, 0 < x i ∧ x i ≤ q ∧
      0 ≤ (x i - m) * ((1 + scaleRadius C q m) * x i - C ^ 2 / m))
    (hB : B ∈ recoveryError (BandReading (fun θ s => velocity θ s - δ)
      (fun θ s => velocity θ s + δ) (rateStates (Iic C)) x) Prod.fst) :
    δ * scaleRadius C q m ≤ B := by
  rw [mem_absoluteError_iff hδ] at hB
  have hΦ₁ := one_le_scaleRadius hC hm hmq
  rcases hδ.eq_or_lt with rfl | hδ'
  · have := hB (1, C) ⟨one_pos, hC, le_rfl⟩ (1, C) ⟨one_pos, hC, le_rfl⟩ (by simp)
    simp only [sub_self] at this
    linarith
  · have hE : 0 < δ * scaleRadius C q m := by positivity
    by_contra! hcon
    obtain ⟨k, hk, hkC⟩ := exists_between (show max 0 (B * C / (δ * scaleRadius C q m)) < C from
      max_lt hC ((div_lt_iff₀ hE).2 (by linarith [mul_lt_mul_of_pos_right hcon hC])))
    have hk₀ := (le_max_left _ _).trans_lt hk
    have hk₁ := (div_lt_iff₀ hE).1 ((le_max_right _ _).trans_lt hk)
    obtain ⟨V, hV, h⟩ := absolute_witness hC hm hmq hδ' hk₀ hkC
    have hN : 0 < 2 * δ * (k / C) * scaleRadius C q m := by positivity
    have := hB (V, k) ⟨hV, hk₀, hkC.le⟩ (V + 2 * δ * (k / C) * scaleRadius C q m, C)
      ⟨by positivity, hC, le_rfl⟩ fun i => h _ (hx i).1 (hx i).2.1 (hx i).2.2
    simp only [add_sub_cancel_left] at this
    have h₁ : k / C * C = k := div_mul_cancel₀ _ hC.ne'
    have h₂ : 2 * δ * (k / C) * scaleRadius C q m * C = 2 * (k * (δ * scaleRadius C q m)) := by
      linear_combination (2 * δ * scaleRadius C q m) * h₁
    have h₃ := mul_le_mul_of_nonneg_right this hC.le
    linarith

/-- **Exact least error of the limiting rate for two settings**, with absolute reading error. -/
theorem isLeast_scaleError_two (hC : 0 < C) (hm : 0 < m) (hmq : m < q) (hδ : 0 ≤ δ) :
    IsLeast (recoveryError (BandReading (fun θ s => velocity θ s - δ)
      (fun θ s => velocity θ s + δ) (rateStates (Iic C)) ![m, q]) Prod.fst)
      (δ * scaleRadius C q m) := by
  have hq : 0 < q := hm.trans hmq
  constructor
  · rw [mem_absoluteError_iff hδ]
    rintro θ ⟨-, hK, hKC⟩ θ' ⟨-, hK', hK'C⟩ h
    have h₁ := (abs_le.1 (h 0)).1
    have h₂ := (abs_le.1 (h 1)).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, velocity] at h₁ h₂
    exact scale_upper_absolute hm hmq hδ hK hK' hKC hK'C h₂ (by linarith)
  · intro B hB
    refine le_of_mem_absoluteError hC hm hmq hδ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) hB
    · simp [hm, hmq.le]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hq, le_rfl, mul_nonneg (sub_nonneg.2 hmq.le) ?_⟩
      have h₁ := scaleRadius_mul (C := C) hm hmq
      have ha₀ : 0 < C ^ 2 / q := by positivity
      have hb₀ : 0 < C ^ 2 / m := by positivity
      refine le_of_mul_le_mul_right (?_ : 0 * (q - m) ≤ _) (sub_pos.2 hmq)
      have h₂ := mul_le_mul_of_nonneg_left h₁.ge hq.le
      have h₃ := mul_pos hq ha₀
      have h₄ := mul_pos hm hb₀
      have h₅ := mul_pos hq hC
      have h₆ := mul_pos hq hq
      have h₇ := mul_pos hq hm
      have h₈ := mul_pos hq (sub_pos.2 hmq)
      linarith

theorem bestLow_pos (hC : 0 < C) (hq : 0 < q) : 0 < bestLow C q := by
  rw [bestLow]
  positivity

theorem bestLow_mul (hC : 0 < C) (hq : 0 < q) :
    √2 * bestLow C q * (C + q) = C * (q - bestLow C q) := by
  have h : bestLow C q * (C + √2 * (C + q)) = C * q := by
    rw [bestLow, div_mul_cancel₀]
    positivity
  linear_combination h

theorem bestLow_lt (hC : 0 < C) (hq : 0 < q) : bestLow C q < q := by
  have h := bestLow_mul hC hq
  have h₁ : 0 < √2 * bestLow C q * (C + q) := by
    have := bestLow_pos hC hq
    positivity
  rw [h] at h₁
  linarith [(mul_pos_iff_of_pos_left hC).1 h₁]

/-- The sign of `(1 + scaleRadius) * m ^ 2 - C ^ 2` decides on which side of `bestLow` lies `m`. -/
theorem scaleRadius_balance (hm : 0 < m) (hmq : m < q) :
    q * (q - m) * ((1 + scaleRadius C q m) * m ^ 2 - C ^ 2) =
      2 * m ^ 2 * (C + q) ^ 2 - C ^ 2 * (q - m) ^ 2 := by
  have hq : 0 < q := hm.trans hmq
  have h₁ := scaleRadius_mul (C := C) hm hmq
  have ha : C ^ 2 / q * q = C ^ 2 := div_mul_cancel₀ _ hq.ne'
  have hb : C ^ 2 / m * m = C ^ 2 := div_mul_cancel₀ _ hm.ne'
  linear_combination (q * m ^ 2) * h₁ + m ^ 2 * ha + (q * m) * hb

theorem sq_le_balance (hC : 0 < C) (hm : 0 < m) (hmq : m < q) (h : bestLow C q ≤ m) :
    C ^ 2 / m ≤ (1 + scaleRadius C q m) * m := by
  have hq : 0 < q := hm.trans hmq
  have h₁ : C * (q - m) ≤ √2 * m * (C + q) := by
    have h₂ := bestLow_mul hC hq
    have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ √2 * (C + q) + C by positivity)
    linarith
  have h₂ := mul_self_le_mul_self (mul_pos hC (sub_pos.2 hmq)).le h₁
  have h₃ : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h₄ : √2 * m * (C + q) * (√2 * m * (C + q)) = 2 * m ^ 2 * (C + q) ^ 2 := by
    linear_combination (m ^ 2 * (C + q) ^ 2) * h₃
  have h₅ : 0 ≤ q * (q - m) * ((1 + scaleRadius C q m) * m ^ 2 - C ^ 2) := by
    rw [scaleRadius_balance hm hmq]
    linarith
  have h₆ := (mul_nonneg_iff_of_pos_left (mul_pos hq (sub_pos.2 hmq))).1 h₅
  rw [div_le_iff₀ hm]
  linarith

theorem bestLow_balance (hC : 0 < C) (hq : 0 < q) :
    C ^ 2 / bestLow C q = (1 + scaleRadius C q (bestLow C q)) * bestLow C q := by
  have hm := bestLow_pos hC hq
  have hmq := bestLow_lt hC hq
  have h₃ : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h₂ := bestLow_mul hC hq
  have h₅ := scaleRadius_balance (C := C) hm hmq
  have h₄ : 2 * bestLow C q ^ 2 * (C + q) ^ 2 - C ^ 2 * (q - bestLow C q) ^ 2 = 0 := by
    linear_combination (-(bestLow C q ^ 2 * (C + q) ^ 2)) * h₃ +
      (√2 * bestLow C q * (C + q) + C * (q - bestLow C q)) * h₂
  rw [h₄] at h₅
  have h₆ := (mul_eq_zero.1 h₅).resolve_left (mul_pos hq (sub_pos.2 hmq)).ne'
  rw [div_eq_iff hm.ne']
  linarith

/-- **Exact least error of the limiting rate over all finite designs in `[p, q]`** and all
estimators, for readings with absolute error `δ`. Two settings attain it: `q`, and the larger of `p`
and `bestLow C q`. -/
theorem isLeast_scaleDesignError (hC : 0 < C) (hp : 0 < p) (hpq : p < q) (hδ : 0 ≤ δ) :
    IsLeast (designError (fun θ s => velocity θ s - δ) (fun θ s => velocity θ s + δ)
      (rateStates (Iic C)) (Icc p q) Prod.fst)
      (δ * scaleRadius C q (max p (bestLow C q))) := by
  have hq : 0 < q := hp.trans hpq
  have hm : 0 < max p (bestLow C q) := lt_max_of_lt_left hp
  have hmq : max p (bestLow C q) < q := max_lt hpq (bestLow_lt hC hq)
  constructor
  · refine ⟨2, ![max p (bestLow C q), q], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      (isLeast_scaleError_two hC hm hmq hδ).1⟩
    · exact ⟨le_max_left _ _, hmq.le⟩
    · exact ⟨hpq.le, le_rfl⟩
  · rintro B ⟨n, x, hx, hB⟩
    refine le_of_mem_absoluteError hC hm hmq hδ (fun i => ⟨hp.trans_le (hx i).1, (hx i).2, ?_⟩) hB
    have hΦ₁ := one_le_scaleRadius hC hm hmq
    rcases le_total (max p (bestLow C q)) (x i) with h | h
    · have h₁ := sq_le_balance hC hm hmq (le_max_right _ _)
      have h₂ := mul_le_mul_of_nonneg_left h
        (show 0 ≤ 1 + scaleRadius C q (max p (bestLow C q)) by linarith)
      exact mul_nonneg (sub_nonneg.2 h) (by linarith)
    · rcases le_total (bestLow C q) p with h' | h'
      · rw [max_eq_left h'] at h ⊢
        rw [le_antisymm h (hx i).1, sub_self, zero_mul]
      · rw [max_eq_right h'] at h hΦ₁ ⊢
        rw [bestLow_balance hC hq, ← mul_sub]
        have := mul_nonneg (show 0 ≤ 1 + scaleRadius C q (bestLow C q) by linarith)
          (mul_self_nonneg (x i - bestLow C q))
        linarith

/-- `bestLow C q` is the only best partner of `q`. -/
theorem scaleRadius_bestLow_lt (hC : 0 < C) (hm : 0 < m) (hmq : m < q) (hne : m ≠ bestLow C q) :
    scaleRadius C q (bestLow C q) < scaleRadius C q m := by
  have hq : 0 < q := hm.trans hmq
  have hm' := bestLow_pos hC hq
  have hmq' := bestLow_lt hC hq
  have hΦ := scaleRadius_mul (C := C) hm' hmq'
  have hΦ₁ := one_le_scaleRadius hC hm' hmq'
  have hbal := bestLow_balance hC hq
  have hb : C ^ 2 / m * m = C ^ 2 := div_mul_cancel₀ _ hm.ne'
  have hb' : C ^ 2 / bestLow C q * bestLow C q = C ^ 2 := div_mul_cancel₀ _ hm'.ne'
  have hsq : 0 < (1 + scaleRadius C q (bestLow C q)) *
      ((m - bestLow C q) * (m - bestLow C q)) :=
    mul_pos (by linarith) (mul_self_pos.2 (sub_ne_zero.2 hne))
  refine lt_of_mul_lt_mul_right (?_ : _ * (q - m) < _ * (q - m)) (sub_pos.2 hmq).le
  rw [scaleRadius_mul hm hmq]
  refine lt_of_mul_lt_mul_right (?_ : _ * m < _ * m) hm.le
  have e : (C ^ 2 / q + C ^ 2 / m + 4 * C + q + m) * m -
      scaleRadius C q (bestLow C q) * (q - m) * m =
        (1 + scaleRadius C q (bestLow C q)) * ((m - bestLow C q) * (m - bestLow C q)) := by
    linear_combination hb - hb' - m * hΦ + (bestLow C q - m) * hbal
  linarith

/-- **When a middle setting beats the lowest one.** With absolute reading error, some setting
strictly between `p` and `q` is a better partner of `q` than `p` exactly when `p < bestLow C q`. -/
theorem interior_setting_helps_iff (hC : 0 < C) (hp : 0 < p) (hpq : p < q) :
    (∃ m, p < m ∧ m < q ∧ scaleRadius C q m < scaleRadius C q p) ↔ p < bestLow C q := by
  have hq : 0 < q := hp.trans hpq
  constructor
  · rintro ⟨m, hpm, hmq, h⟩
    by_contra! hcon
    have h₁ := isLeast_scaleDesignError hC hp hpq zero_le_one
    rw [max_eq_left hcon, one_mul] at h₁
    have h₂ := h₁.2 ⟨2, ![m, q], Fin.forall_fin_two.2 ⟨⟨hpm.le, hmq.le⟩, ⟨hpq.le, le_rfl⟩⟩,
      (isLeast_scaleError_two hC (hp.trans hpm) hmq zero_le_one).1⟩
    linarith
  · intro h
    exact ⟨_, h, bestLow_lt hC hq, scaleRadius_bestLow_lt hC hp hpq h.ne⟩

/-- **Absolute error says nothing about the half-saturation setting.** If the limiting rate has no
positive lower bound, the least error for `K ∈ (0, C]` is `C / 2` whatever the settings, the same as
without any reading. -/
theorem isLeast_halfPointError_absolute {x : ι → ℝ} (hC : 0 < C) (hx : ∀ i, 0 < x i)
    (hδ : 0 < δ) :
    IsLeast (recoveryError (BandReading (fun θ s => velocity θ s - δ)
      (fun θ s => velocity θ s + δ) (rateStates (Iic C)) x) Prod.snd) (C / 2) := by
  constructor
  · rw [mem_absoluteError_iff hδ.le]
    rintro θ ⟨-, hK, -⟩ θ' ⟨-, -, hK'C⟩ -
    have : θ'.2 ≤ C := hK'C
    linarith
  · intro B hB
    rw [mem_absoluteError_iff hδ.le] at hB
    have h := le_of_forall_admissible (a := C - 2 * B) (E := 1) (r := 0) hC le_rfl hC.le
      zero_le_one fun k hk hkC _ => by
        have hv : ∀ K, 0 < K → ∀ i, 0 < velocity (δ, K) (x i) ∧ velocity (δ, K) (x i) ≤ δ :=
          fun K hK i => by
            refine ⟨velocity_pos (K := univ) ⟨hδ, hK, mem_univ _⟩ (hx i), ?_⟩
            rw [velocity, div_le_iff₀ (add_pos hK (hx i))]
            linarith [mul_pos hδ hK]
        have h₃ := hB (δ, k) ⟨hδ, hk, hkC⟩ (δ, C) ⟨hδ, hC, le_rfl⟩ fun i => by
          have h₁ := hv k hk i
          have h₂ := hv C hC i
          rw [abs_le]
          constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        simp only at h₃
        linarith
    linarith

end Absolute

end

end FormalChem.Foundations.SaturatingRateRecovery
