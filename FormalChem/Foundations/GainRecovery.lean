module

public import FormalChem.Foundations.WorstCaseRecovery
public import Mathlib.Tactic.FieldSimp

/-!
# Concentration recovery with an uncertain gain

A single reading for concentration x can be any point of [a x - e, b x + e].
The upper concentration limit C and the two gain bounds are known. The worst
indistinguishable pair includes C itself. Its partner is the smallest feasible
concentration for the lowest possible reading at C.

## Physical scope

This is a deterministic interval model for a linear instrument with zero nominal
offset. The interval is assumed fully attainable. There is no distributional
assumption, repeated calibration or claim that a particular instrument is linear.
Concentration and reading use fixed units, and gain is reading per concentration.
-/

@[expose] public section

namespace FormalChem.Foundations.GainRecovery

open WorstCaseRecovery

/-- Possible readings, including the concentration restriction in the relation. -/
def reading (a b e C x z : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ C ∧ a * x - e ≤ z ∧ z ≤ b * x + e

variable {a b e C : ℝ}

/-- Sharp error criterion. The cap binds precisely when zero and C can share a reading. -/
theorem mem_gainError_iff (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (he : 0 ≤ e) (hC : 0 ≤ C) (B : ℝ) :
    B ∈ recoveryError (reading a b e C) id ↔
      min C (((b - a) * C + 2 * e) / b) ≤ 2 * B := by
  rw [mem_recoveryError_iff]
  simp only [id_eq]
  have htop : a * C - e ≤ b * C + e := by
    linarith [mul_le_mul_of_nonneg_right hab hC]
  constructor
  · intro h
    have ht : reading a b e C C (a * C - e) := ⟨hC, le_rfl, le_rfl, htop⟩
    by_cases hz : a * C ≤ 2 * e
    · have hzero : reading a b e C 0 (a * C - e) :=
        ⟨le_rfl, hC, by linarith [mul_nonneg ha hC], by linarith⟩
      exact (min_le_left _ _).trans (by linarith [h 0 C _ hzero ht])
    · let x := (a * C - 2 * e) / b
      have hx : 0 ≤ x := div_nonneg (by linarith) hb.le
      have hxC : x ≤ C := (div_le_iff₀ hb).2 (by linarith)
      have hbx : b * x = a * C - 2 * e := by
        dsimp [x]
        field_simp
      have hr : reading a b e C x (a * C - e) :=
        ⟨hx, hxC, by linarith [mul_le_mul_of_nonneg_left hxC ha], by linarith⟩
      apply (min_le_right _ _).trans
      rw [div_le_iff₀ hb]
      linarith [mul_le_mul_of_nonneg_left (h x C _ hr ht) hb.le]
  · intro h x y z hx hy
    obtain ⟨hx0, _, _, hzx⟩ := hx
    obtain ⟨_, hyC, hyz, _⟩ := hy
    apply le_trans _ h
    refine le_min (by linarith) ((le_div_iff₀ hb).2 ?_)
    linarith [mul_le_mul_of_nonneg_left hyC (sub_nonneg.mpr hab)]

/-- The minimax radius is attained, including zero noise and a zero concentration cap. -/
theorem isLeast_gainError (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (he : 0 ≤ e) (hC : 0 ≤ C) :
    IsLeast (recoveryError (reading a b e C) id)
      (min C (((b - a) * C + 2 * e) / b) / 2) := by
  constructor
  · rw [mem_gainError_iff ha hab hb he hC]
    linarith
  · intro B hB
    rw [mem_gainError_iff ha hab hb he hC] at hB
    linarith

end FormalChem.Foundations.GainRecovery
