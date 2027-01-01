module

public import FormalChem.Foundations.WorstCaseRecovery

/-!
# Concentration from a panel with hidden instrument failures

Each scenario specifies which channels are reliable. On those channels the
gain lies in [a,b] and absolute noise is bounded by e. All combinations of
allowed readings are possible. A failed channel may report any real number.
The estimator sees the readings alone. The concentration lies in [0,C].

The diameter reduces to one scalar inequality per jointly reliable channel
for each pair of scenarios. Every feasible gap can be witnessed at the cap,
even when neither scenario can be inferred. No finiteness or probability
assumptions are needed.

## Physical Scope

- This is a deterministic interval model in fixed concentration and reading units.
- Each reliable gain is nonnegative. Offsets are included in the additive error.
- All choices of readings inside the intervals must be jointly attainable.
- A shared unknown drift or calibration constraint can invalidate the lower bound.
- The upper bound still applies to restrictions of the allowed observations.
-/

@[expose] public section

namespace FormalChem.Foundations.PanelRecovery

open WorstCaseRecovery

variable {I S : Type*} (good : S → I → Prop) (a b e : I → ℝ) (C : ℝ)

/-- Observations under some unreported reliability scenario. -/
def panel (x : ℝ) (z : I → ℝ) : Prop :=
  0 ≤ x ∧ x ≤ C ∧ ∃ s, ∀ i, good s i →
    a i * x - e i ≤ z i ∧ z i ≤ b i * x + e i

/-- Candidate separations, with the observations eliminated. -/
def gaps : Set ℝ :=
  {d | 0 ≤ d ∧ d ≤ C ∧ ∃ s t, ∀ i, good s i → good t i →
    b i * d ≤ (b i - a i) * C + 2 * e i}

variable [Nonempty S] (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
  (he : ∀ i, 0 ≤ e i) (hC : 0 ≤ C)

include hab he hC in
private theorem zero_gap : 0 ∈ gaps good a b e C := by
  obtain ⟨s⟩ := ‹Nonempty S›
  refine ⟨le_rfl, hC, s, s, fun i _ _ => ?_⟩
  linarith [mul_nonneg (sub_nonneg.mpr (hab i)) hC, he i]

include ha hab he hC in
/-- A scalar test for any proposed uniform error budget. -/
theorem mem_panelError_iff (B : ℝ) :
    B ∈ recoveryError (panel good a b e C) id ↔
      ∀ d ∈ gaps good a b e C, d ≤ 2 * B := by
  classical
  rw [mem_recoveryError_iff]
  simp only [id_eq]
  constructor
  · rintro h d ⟨hd, hdC, s, t, hst⟩
    let z := fun i => if good t i then a i * C - e i else a i * (C - d) - e i
    have hx : panel good a b e C (C - d) z := by
      refine ⟨by linarith, by linarith, s, fun i hi => ?_⟩
      dsimp [z]
      split
      next ht =>
          constructor
          · linarith [mul_nonneg (ha i) hd]
          · linarith [hst i hi ht]
      next =>
        have hmul := mul_le_mul_of_nonneg_right (hab i) (sub_nonneg.mpr hdC)
        exact ⟨le_rfl, by linarith [he i]⟩
    have hy : panel good a b e C C z := by
      refine ⟨hC, le_rfl, t, fun i hi => ?_⟩
      dsimp [z]
      rw [ite_eq_left hi]
      exact ⟨le_rfl, by linarith [mul_le_mul_of_nonneg_right (hab i) hC, he i]⟩
    linarith [h _ _ _ hx hy]
  · rintro h x y z ⟨hx, _, s, hs⟩ ⟨_, hy, t, ht⟩
    by_cases hxy : x ≤ y
    · apply h
      refine ⟨sub_nonneg.mpr hxy, by linarith, s, t, fun i hi hj => ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (hab i))
      linarith [(hs i hi).2, (ht i hj).1]
    · linarith [h 0 (zero_gap good a b e C hab he hC)]

include ha hab he hC in
/-- Half the supremal feasible gap is attainable and optimal. -/
theorem isLeast_panelError :
    IsLeast (recoveryError (panel good a b e C) id) (sSup (gaps good a b e C) / 2) := by
  have hb : BddAbove (gaps good a b e C) := ⟨C, fun _ hd => hd.2.1⟩
  constructor
  · rw [mem_panelError_iff good a b e C ha hab he hC]
    intro d hd
    linarith [le_csSup hb hd]
  · intro B hB
    rw [mem_panelError_iff good a b e C ha hab he hC] at hB
    linarith [csSup_le ⟨0, zero_gap good a b e C hab he hC⟩ hB]

end FormalChem.Foundations.PanelRecovery
