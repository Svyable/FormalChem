module

public import FormalChem.Foundations.IntervalReadingRecovery
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Basic

/-!
# When the two end settings are as good as any design

A state `θ` in a known set `P` is measured at settings chosen by the experimenter. At setting `s`
the reading can be any number in the band `[lo θ s, hi θ s]`. Two states are *confusable* at `s`
when their bands meet there.

* `mem_bandError_iff`: an error `B` is guaranteed by a design exactly when two states confusable at
  every setting used have targets at most `2 * B` apart.
* `designError_eq_ends`: if states confusable at `p` and at `q` are confusable in between, the
  design `{p, q}` is as good as every finite design in `[p, q]`, for every target and estimator.
* `endsConfuse_iff`: that condition is also necessary, if the claim is to hold for all targets and
  all smaller sets of states.
* `endsConfuse_of_affine`: the condition holds when, after clearing denominators, the comparison of
  two bands is affine in the setting. This covers a line read with relative error, and any reading
  that becomes such a line in other coordinates.
* `recoveryError_pullback`: renaming the states does not change the guaranteed errors.

## Provenance
The first statement specializes the classical identity "least error is half the diameter of the set
of targets sharing a record" of optimal recovery (see `IntervalReadingRecovery`). The rest is
elementary order theory; no novelty is claimed for it.

## Physical Scope
- Settings may be any preordered type; readings are real numbers and clients supply units.
- Errors are deterministic bounds and may depend on the state and on the setting.
-/

@[expose] public section

namespace FormalChem.Foundations.ConfusableSettings

open Set IntervalReadingRecovery

noncomputable section

variable {Θ Θ' X Z ι : Type*} {lo hi : Θ → X → ℝ} {P : Set Θ} {τ : Θ → ℝ} {B : ℝ}

/-- The state `θ ∈ P` can produce the record `z` from the settings `x`: every entry lies in the band
of `θ` at its setting. -/
def BandReading (lo hi : Θ → X → ℝ) (P : Set Θ) (x : ι → X) (θ : Θ) (z : ι → ℝ) : Prop :=
  θ ∈ P ∧ ∀ i, lo θ (x i) ≤ z i ∧ z i ≤ hi θ (x i)

/-- The settings at which the bands of two states meet. -/
def confusable (lo hi : Θ → X → ℝ) (θ θ' : Θ) : Set X :=
  {s | lo θ s ≤ hi θ' s ∧ lo θ' s ≤ hi θ s}

/-- An error `B` is guaranteed exactly when states confusable at every setting used have targets at
most `2 * B` apart. -/
theorem mem_bandError_iff {x : ι → X} (hle : ∀ θ ∈ P, ∀ i, lo θ (x i) ≤ hi θ (x i)) :
    B ∈ recoveryError (BandReading lo hi P x) τ ↔ ∀ θ ∈ P, ∀ θ' ∈ P,
      (∀ i, x i ∈ confusable lo hi θ θ') → τ θ' - τ θ ≤ 2 * B := by
  rw [mem_recoveryError_iff]
  constructor
  · intro h θ hθ θ' hθ' hc
    exact h θ θ' (fun i => max (lo θ (x i)) (lo θ' (x i)))
      ⟨hθ, fun i => ⟨le_max_left _ _, max_le (hle θ hθ i) (hc i).2⟩⟩
      ⟨hθ', fun i => ⟨le_max_right _ _, max_le (hc i).1 (hle θ' hθ' i)⟩⟩
  · rintro h θ θ' z ⟨hθ, hz⟩ ⟨hθ', hz'⟩
    exact h θ hθ θ' hθ' fun i => ⟨(hz i).1.trans (hz' i).2, (hz' i).1.trans (hz i).2⟩

/-- The errors guaranteed by some finite design with all settings in `S` and some estimator. -/
def designError (lo hi : Θ → X → ℝ) (P : Set Θ) (S : Set X) (τ : Θ → ℝ) : Set ℝ :=
  {B | ∃ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) ∧ B ∈ recoveryError (BandReading lo hi P x) τ}

/-- States of `P` confusable at `p` and at `q` are confusable at every setting in between. -/
def EndsConfuse [Preorder X] (lo hi : Θ → X → ℝ) (P : Set Θ) (p q : X) : Prop :=
  ∀ θ ∈ P, ∀ θ' ∈ P, p ∈ confusable lo hi θ θ' → q ∈ confusable lo hi θ θ' →
    Icc p q ⊆ confusable lo hi θ θ'

/-- **The two ends are as good as any design.** No finite design in `[p, q]` guarantees an error
that the design `{p, q}` does not. -/
theorem designError_eq_ends [Preorder X] {p q : X} (hpq : p ≤ q)
    (hle : ∀ θ ∈ P, ∀ s ∈ Icc p q, lo θ s ≤ hi θ s) (h : EndsConfuse lo hi P p q) :
    designError lo hi P (Icc p q) τ = recoveryError (BandReading lo hi P ![p, q]) τ := by
  have hx : ∀ i, (![p, q] : Fin 2 → X) i ∈ Icc p q := by
    simp [Fin.forall_fin_two, hpq]
  ext B
  constructor
  · rintro ⟨n, x, hxS, hB⟩
    rw [mem_bandError_iff fun θ hθ i => hle θ hθ _ (hxS i)] at hB
    rw [mem_bandError_iff fun θ hθ i => hle θ hθ _ (hx i)]
    exact fun θ hθ θ' hθ' hc => hB θ hθ θ' hθ' fun i =>
      h θ hθ θ' hθ' (hc 0) (hc 1) (hxS i)
  · exact fun hB => ⟨2, ![p, q], hx, hB⟩

/-- **When the ends always suffice.** The two ends are as good as every finite design, for all
targets and all smaller sets of states, exactly when states confusable at both ends are confusable
in between. -/
theorem endsConfuse_iff [Preorder X] {p q : X} (hpq : p ≤ q)
    (hle : ∀ θ ∈ P, ∀ s ∈ Icc p q, lo θ s ≤ hi θ s) :
    EndsConfuse lo hi P p q ↔ ∀ Q ⊆ P, ∀ τ : Θ → ℝ,
      designError lo hi Q (Icc p q) τ ⊆ recoveryError (BandReading lo hi Q ![p, q]) τ := by
  classical
  constructor
  · intro h Q hQ τ
    exact (designError_eq_ends hpq (fun θ hθ => hle θ (hQ hθ))
      fun θ hθ θ' hθ' => h θ (hQ hθ) θ' (hQ hθ')).subset
  · intro H θ hθ θ' hθ' hp hq s hs
    by_contra hcon
    have hne : θ ≠ θ' := by
      rintro rfl
      exact hcon ⟨hle θ hθ s hs, hle θ hθ s hs⟩
    have hQ : ({θ, θ'} : Set Θ) ⊆ P := by
      rintro η (rfl | rfl)
      · exact hθ
      · exact hθ'
    have h₀ : (0 : ℝ) ∈ designError lo hi {θ, θ'} (Icc p q) fun η => if η = θ' then 1 else 0 := by
      refine ⟨1, fun _ => s, fun _ => hs, ?_⟩
      rw [mem_bandError_iff fun η hη _ => hle η (hQ hη) s hs]
      rintro η (rfl | rfl) η' (rfl | rfl) hc
      · simp
      · exact (hcon (hc 0)).elim
      · simp [hne]
      · simp
    have hx : ∀ i, (![p, q] : Fin 2 → X) i ∈ Icc p q := by
      simp [Fin.forall_fin_two, hpq]
    have h₁ := H _ hQ _ h₀
    rw [mem_bandError_iff fun η hη i => hle η (hQ hη) _ (hx i)] at h₁
    have h₂ := h₁ θ (by simp) θ' (by simp) (Fin.forall_fin_two.2 ⟨hp, hq⟩)
    norm_num [hne] at h₂

/-- **Affine comparisons.** If comparing the bands of any two states is an affine condition on the
setting, states confusable at two settings are confusable in between. -/
theorem endsConfuse_of_affine {lo hi : Θ → ℝ → ℝ} {p q : ℝ} (f g : Θ → Θ → ℝ)
    (h : ∀ θ ∈ P, ∀ θ' ∈ P, ∀ s ∈ Icc p q, lo θ s ≤ hi θ' s ↔ f θ θ' + g θ θ' * s ≤ 0) :
    EndsConfuse lo hi P p q := by
  have key : ∀ θ ∈ P, ∀ θ' ∈ P, lo θ p ≤ hi θ' p → lo θ q ≤ hi θ' q →
      ∀ s ∈ Icc p q, lo θ s ≤ hi θ' s := by
    intro θ hθ θ' hθ' h₁ h₂ s hs
    have hpq := hs.1.trans hs.2
    rw [h θ hθ θ' hθ' _ ⟨le_rfl, hpq⟩] at h₁
    rw [h θ hθ θ' hθ' _ ⟨hpq, le_rfl⟩] at h₂
    rw [h θ hθ θ' hθ' s hs]
    rcases le_total (g θ θ') 0 with hg | hg
    · linarith [mul_le_mul_of_nonpos_left hs.1 hg]
    · linarith [mul_le_mul_of_nonneg_left hs.2 hg]
  exact fun θ hθ θ' hθ' h₁ h₂ s hs =>
    ⟨key θ hθ θ' hθ' h₁.1 h₂.1 s hs, key θ' hθ' θ hθ h₁.2 h₂.2 s hs⟩

/-- Reading factors `α` and `β` enter a comparison only through their ratio. -/
theorem mul_le_mul_iff_ratio {α β a b : ℝ} (hα : 0 < α) : α * a ≤ β * b ↔ a ≤ β / α * b := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm a]

/-- Renaming the states by a map onto all states with a record changes no guaranteed error. -/
theorem recoveryError_pullback {Rec : Θ → Z → Prop} {Rec' : Θ' → Z → Prop} (f : Θ → Θ')
    (hf : ∀ θ z, Rec θ z ↔ Rec' (f θ) z) (hs : ∀ θ' z, Rec' θ' z → ∃ θ, f θ = θ')
    (τ : Θ' → ℝ) : recoveryError Rec (fun θ => τ (f θ)) = recoveryError Rec' τ := by
  ext B
  rw [mem_recoveryError_iff, mem_recoveryError_iff]
  constructor
  · intro h θ₁ θ₂ z h₁ h₂
    obtain ⟨η₁, rfl⟩ := hs _ _ h₁
    obtain ⟨η₂, rfl⟩ := hs _ _ h₂
    exact h η₁ η₂ z ((hf _ _).2 h₁) ((hf _ _).2 h₂)
  · exact fun h θ₁ θ₂ z h₁ h₂ => h _ _ z ((hf _ _).1 h₁) ((hf _ _).1 h₂)

end

end FormalChem.Foundations.ConfusableSettings
