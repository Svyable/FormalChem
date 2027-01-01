module

public import FormalChem.Foundations.GainRecovery
import Mathlib.Tactic.NormNum

/-!
# Sharp recovery with a separately measured reference sharing an uncertain gain

The sample and a positive known reference use a single unknown positive gain.
Reference and sample errors have independent deterministic interval bounds.
The reference restricts gain differences of indistinguishable states; the
sharp concentration ambiguity is therefore the uncalibrated expression with
a reduced effective upper gain.

## Physical Scope
- The reference amount R is known and positive. Gain lies in the closed interval
  [a,b], with a strictly positive; concentration lies in [0,C].
- Both measurements share the same gain within a state, with zero nominal offset.
  The two error intervals are independently attainable.
- Errors are additive in reading units and are bounded, not probabilistic.
- The result concerns minimax absolute concentration error over this model;
  it makes no instrument-specific precision claim.
- The native WorstCaseRecovery relation supplies the estimator criterion.
  The reference is a separate known specimen, not standard addition.
-/

@[expose] public section

namespace FormalChem.Foundations.ReferenceGainRecovery

open WorstCaseRecovery

/-- A possible record of the reference and sample, given gain and concentration. -/
def reading (a b C R er es : ℝ) (θ z : ℝ × ℝ) : Prop :=
  a ≤ θ.1 ∧ θ.1 ≤ b ∧ 0 ≤ θ.2 ∧ θ.2 ≤ C ∧
    |z.1 - R * θ.1| ≤ er ∧ |z.2 - θ.1 * θ.2| ≤ es

/-- Maximum gain of the lower-concentration state relative to minimum gain a. -/
noncomputable def effectiveUpper (a b R er : ℝ) : ℝ := min b (a + 2 * er / R)

/-- The exact concentration-diameter bound in convenient truncated form. -/
noncomputable def diameter (a b C R er es : ℝ) : ℝ :=
  let B := effectiveUpper a b R er
  min C (((B - a) * C + 2 * es) / B)

variable {a b C R er es : ℝ}

private theorem upper_ge (hab : a ≤ b) (hR : 0 < R) (her : 0 ≤ er) :
    a ≤ effectiveUpper a b R er := by
  exact le_min hab (le_add_of_nonneg_right (div_nonneg (by linarith) hR.le))

/-- Every two compatible states have ordered concentration difference bounded by the diameter. -/
theorem compatible_gap_le (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hR : 0 < R) (her : 0 ≤ er) (hes : 0 ≤ es)
    {θ₁ θ₂ z : ℝ × ℝ} (h₁ : reading a b C R er es θ₁ z)
    (h₂ : reading a b C R er es θ₂ z) :
    θ₂.2 - θ₁.2 ≤ diameter a b C R er es := by
  rcases h₁ with ⟨_, hg₁b, hc₁, _, hr₁, hs₁⟩
  rcases h₂ with ⟨hg₂, _, hc₂, hc₂C, hr₂, hs₂⟩
  let B := effectiveUpper a b R er
  have hBa : a ≤ B := upper_ge hab hR her
  have hB : 0 < B := ha.trans_le hBa
  change θ₂.2 - θ₁.2 ≤ min C (((B - a) * C + 2 * es) / B)
  by_cases horder : θ₁.2 ≤ θ₂.2
  · have hr : R * (θ₁.1 - θ₂.1) ≤ 2 * er := by
      linarith [(abs_le.mp hr₁).1, (abs_le.mp hr₂).2]
    have hd : θ₁.1 - θ₂.1 ≤ 2 * er / R :=
      (le_div_iff₀ hR).2 (by linarith only [hr, mul_comm R (θ₁.1 - θ₂.1)])
    have hs : θ₂.1 * θ₂.2 - θ₁.1 * θ₁.2 ≤ 2 * es := by
      linarith [(abs_le.mp hs₁).2, (abs_le.mp hs₂).1]
    have hcap₁ : a * θ₂.2 ≤ b * θ₁.2 + 2 * es := by
      linarith [mul_le_mul_of_nonneg_right hg₂ hc₂,
        mul_le_mul_of_nonneg_right hg₁b hc₁, hs]
    have hcap₂ : a * θ₂.2 ≤ (a + 2 * er / R) * θ₁.2 + 2 * es := by
      have hgap := mul_le_mul_of_nonneg_right hg₂ (sub_nonneg.mpr horder)
      have hshift := mul_le_mul_of_nonneg_right hd hc₁
      nlinarith only [hgap, hshift, hs]
    have hcap : a * θ₂.2 ≤ B * θ₁.2 + 2 * es := by
      rcases le_total b (a + 2 * er / R) with h | h
      · simpa only [B, effectiveUpper, min_eq_left h] using hcap₁
      · simpa only [B, effectiveUpper, min_eq_right h] using hcap₂
    refine le_min (by linarith) ((le_div_iff₀ hB).2 ?_)
    nlinarith only [hcap, mul_le_mul_of_nonneg_left hc₂C (sub_nonneg.mpr hBa)]
  · have hn : 0 ≤ ((B - a) * C + 2 * es) / B :=
      div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hBa) hC]) hB.le
    exact (sub_nonpos.mpr (le_of_not_ge horder)).trans (le_min hC hn)

/-- The largest compatible difference is attained by a sample at the concentration cap. -/
theorem compatible_gap_attained (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hR : 0 < R) (her : 0 ≤ er) (hes : 0 ≤ es) :
    ∃ θ₁ θ₂ z : ℝ × ℝ, reading a b C R er es θ₁ z ∧
      reading a b C R er es θ₂ z ∧ θ₂.2 - θ₁.2 = diameter a b C R er es := by
  let B := effectiveUpper a b R er
  have hBa : a ≤ B := upper_ge hab hR her
  have hB : 0 < B := ha.trans_le hBa
  have hBb : B ≤ b := min_le_left _ _
  have hBd : B ≤ a + 2 * er / R := min_le_right _ _
  have href0 : 0 ≤ R * (B - a) := mul_nonneg hR.le (sub_nonneg.mpr hBa)
  have href : R * (B - a) ≤ 2 * er := by
    have h := (le_div_iff₀ hR).1 (show B - a ≤ 2 * er / R by linarith)
    simpa only [mul_comm R (B - a)] using h
  let x := max 0 ((a * C - 2 * es) / B)
  have hx : 0 ≤ x := le_max_left _ _
  have hxc : x ≤ C := max_le hC
    ((div_le_iff₀ hB).2 (by nlinarith [mul_le_mul_of_nonneg_right hBa hC]))
  have hs0 : 0 ≤ a * C - B * x := by
    by_cases h : a * C ≤ 2 * es
    · have hzero : x = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hB.le)
      rw [hzero, mul_zero, sub_zero]
      exact mul_nonneg ha.le hC
    · have hx' : x = (a * C - 2 * es) / B :=
        max_eq_right (div_nonneg (by linarith) hB.le)
      rw [hx']
      have heq : B * ((a * C - 2 * es) / B) = a * C - 2 * es := by
        field_simp [hB.ne']
      linarith
  have hs : a * C - B * x ≤ 2 * es := by
    have h := (div_le_iff₀ hB).1 (le_max_right 0 ((a * C - 2 * es) / B) : _ ≤ x)
    linarith only [h, mul_comm B x]
  let z : ℝ × ℝ := ((R * B + R * a) / 2, (B * x + a * C) / 2)
  refine ⟨(B, x), (a, C), z, ?_, ?_, ?_⟩
  · refine ⟨hBa, hBb, hx, hxc, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    all_goals dsimp [z]
    all_goals nlinarith only [href, href0, hs, hs0, her, hes]
  · refine ⟨le_rfl, hab, hC, le_rfl, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    all_goals dsimp [z]
    all_goals nlinarith only [href, href0, hs, hs0, her, hes]
  · change C - x = min C (((B - a) * C + 2 * es) / B)
    by_cases h : a * C ≤ 2 * es
    · have hx' : x = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hB.le)
      rw [hx', sub_zero, min_eq_left]
      exact (le_div_iff₀ hB).2 (by nlinarith only [h])
    · have hx' : x = (a * C - 2 * es) / B :=
        max_eq_right (div_nonneg (by linarith) hB.le)
      rw [hx', min_eq_right ((div_le_iff₀ hB).2 (by nlinarith only [h]))]
      field_simp [hB.ne']; ring

/-- The minimax error for arbitrary estimators of concentration is exactly half the diameter. -/
theorem isLeast_referenceGainError (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hR : 0 < R) (her : 0 ≤ er) (hes : 0 ≤ es) :
    IsLeast (recoveryError (reading a b C R er es) Prod.snd)
      (diameter a b C R er es / 2) := by
  constructor
  · rw [mem_recoveryError_iff]
    intro θ₁ θ₂ z h₁ h₂
    linarith [compatible_gap_le ha hab hC hR her hes h₁ h₂]
  · intro v hv
    rw [mem_recoveryError_iff] at hv
    obtain ⟨θ₁, θ₂, z, h₁, h₂, heq⟩ :=
      compatible_gap_attained ha hab hC hR her hes
    linarith [hv θ₁ θ₂ z h₁ h₂]

/-- A noiseless reference removes all uncertainty in the shared gain. -/
theorem effectiveUpper_exact_reference (hab : a ≤ b) (R : ℝ) :
    effectiveUpper a b R 0 = a := by
  simp [effectiveUpper, min_eq_right hab]

/-- A sufficiently noisy reference cannot improve the uncalibrated upper gain. -/
theorem effectiveUpper_saturated (h : b ≤ a + 2 * er / R) :
    effectiveUpper a b R er = b := min_eq_left h

end FormalChem.Foundations.ReferenceGainRecovery
