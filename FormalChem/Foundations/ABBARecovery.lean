module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Four-run differential calibration

## Physical Scope

A blank, two equal standards and a blank are read at equal time intervals.
The target is the additive response to the standard. The baseline has bounded
first and second differences. Each response also has bounded readout error.
There is no independence, sign or distribution assumption on these errors.
This model excludes carryover and changes in the standard's response.
-/

@[expose] public section

namespace FormalChem.Foundations.ABBARecovery

/-- Four successive scalar readings or baseline levels. -/
structure Trace where
  first : ℝ
  second : ℝ
  third : ℝ
  fourth : ℝ

/-- Bounds on consecutive changes and changes of those changes. -/
def Stable (d c : ℝ) (b : Trace) : Prop :=
  |b.second - b.first| ≤ d ∧ |b.third - b.second| ≤ d ∧
  |b.fourth - b.third| ≤ d ∧
  |b.third - 2 * b.second + b.first| ≤ c ∧
  |b.fourth - 2 * b.third + b.second| ≤ c

/-- Compatibility of an ABBA record with response s. -/
def Fits (d c ε s : ℝ) (y : Trace) : Prop :=
  ∃ b : Trace, Stable d c b ∧
    |y.first - b.first| ≤ ε ∧ |y.second - b.second - s| ≤ ε ∧
    |y.third - b.third - s| ≤ ε ∧ |y.fourth - b.fourth| ≤ ε

/-- Mean standard reading minus mean blank reading. -/
noncomputable def contrast (y : Trace) : ℝ :=
  (y.second + y.third - y.first - y.fourth) / 2

variable {d c ε s : ℝ} {y : Trace}

/-- Either type of stability bounds the same contrast. -/
theorem baseline_bound (h : Stable d c y) : |contrast y| ≤ min d c := by
  obtain ⟨ha, _, hb, hc, hd⟩ := h
  unfold contrast
  apply le_min
  · obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform guarantee for the explicit estimator. -/
theorem contrast_bound (h : Fits d c ε s y) :
    |contrast y - s| ≤ 2 * ε + min d c := by
  obtain ⟨b, hb, h₁, h₂, h₃, h₄⟩ := h
  have h₅ := baseline_bound hb
  unfold contrast at h₅ ⊢
  simp only [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith

/-- Achievable uniform absolute errors for arbitrary rules. -/
def budgets (d c ε : ℝ) : Set ℝ :=
  {r | ∃ f : Trace → ℝ, ∀ s y, Fits d c ε s y → |f y - s| ≤ r}

/-- The two opposite baseline excursions give the same all-zero record.
Even nonlinear estimators cannot improve the contrast. -/
theorem least_budget (hd : 0 ≤ d) (hc : 0 ≤ c) (he : 0 ≤ ε) :
    IsLeast (budgets d c ε) (2 * ε + min d c) := by
  refine ⟨⟨contrast, fun _ _ h => contrast_bound h⟩, ?_⟩
  rintro r ⟨f, hf⟩
  let m := min d c
  have hm : 0 ≤ m := le_min hd hc
  have hmd : m ≤ d := min_le_left _ _
  have hmc : m ≤ c := min_le_right _ _
  let z : Trace := ⟨0, 0, 0, 0⟩
  have hp : Fits d c ε (2 * ε + m) z := by
    refine ⟨⟨-ε, -ε - m, -ε - m, -ε⟩, ?_⟩
    simp only [Stable, z, abs_le]
    repeat' apply And.intro
    all_goals linarith
  have hn : Fits d c ε (-(2 * ε + m)) z := by
    refine ⟨⟨ε, ε + m, ε + m, ε⟩, ?_⟩
    simp only [Stable, z, abs_le]
    repeat' apply And.intro
    all_goals linarith
  change 2 * ε + m ≤ r
  linarith only [(abs_le.mp (hf _ _ hp)).1, (abs_le.mp (hf _ _ hn)).2]

end FormalChem.Foundations.ABBARecovery
