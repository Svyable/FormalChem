/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Four readings of a two-component decay

A discrete two-node Prony reconstruction. The ordered factors remove label ambiguity.

## Physical Scope

Take equally spaced, background-subtracted readings of a linear detector. Two independent
components contribute positive initial signals and retain fixed fractions in (0,1) per step.
The algebra also works for growing signals, so the inverse only requires strict ordering.
Coincident factors and absent components annihilate the determinant. Additional species,
exchange or drifting backgrounds can invalidate the recurrence. Exact identification gives
no noise guarantee, especially near a zero determinant, and does not identify chemical species.
-/

@[expose] public section

namespace Examples.TwoComponentDecay

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The detector adds the two surviving contributions. -/
def reading (a b r s : K) (n : ℕ) : K := a * r ^ n + b * s ^ n

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The determinant measures both amplitude loss and factor coalescence. -/
theorem determinant (a b r s : K) :
    reading a b r s 0 * reading a b r s 2 - reading a b r s 1 ^ 2 =
      a * b * (s - r) ^ 2 := by
  unfold reading
  ring

/-- Recover the coefficients of the monic quadratic with roots r and s. -/
theorem coefficients {a b r s : K} (ha : 0 < a) (hb : 0 < b) (hrs : r < s)
    (y : ℕ → K) (h : ∀ n < 4, y n = reading a b r s n) :
    (y 0 * y 3 - y 1 * y 2) / (y 0 * y 2 - y 1 ^ 2) = r + s ∧
    (y 1 * y 3 - y 2 ^ 2) / (y 0 * y 2 - y 1 ^ 2) = r * s := by
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), determinant]
  have hd := (mul_pos (mul_pos ha hb) (pow_pos (sub_pos.mpr hrs) 2)).ne'
  constructor <;> apply (div_eq_iff hd).2 <;> unfold reading <;> ring

/-- Four matching readings force both per-step factors and initial signals to agree. -/
theorem identify {a b r s c d u v : K}
    (ha : 0 < a) (hb : 0 < b) (hrs : r < s)
    (hc : 0 < c) (hd : 0 < d) (huv : u < v)
    (h : ∀ n < 4, reading a b r s n = reading c d u v n) :
    r = u ∧ s = v ∧ a = c ∧ b = d := by
  obtain ⟨h₁, h₂⟩ := coefficients ha hb hrs (reading a b r s) (fun _ _ => rfl)
  obtain ⟨h₃, h₄⟩ := coefficients hc hd huv _ h
  have hs := h₁.symm.trans h₃
  have hp := h₂.symm.trans h₄
  have hz : (r - u) * (r - v) = 0 := by
    linear_combination r * hs - hp
  have hr : r = u := by
    rcases mul_eq_zero.mp hz with e | e
    · exact sub_eq_zero.mp e
    · linarith
  have ht : s = v := by linarith
  subst u
  subst v
  have e₀ := h 0 (by decide)
  have e₁ := h 1 (by decide)
  simp only [reading, pow_zero, pow_one, mul_one] at e₀ e₁
  have he : (a - c) * (s - r) = 0 := by
    linear_combination s * e₀ - e₁
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_pos.mpr hrs).ne')
  exact ⟨rfl, rfl, hac, by linarith⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- With equal retention, even the entire trace cannot distinguish a redistribution. -/
theorem coalescence (a b r t : K) :
    reading (a + t) (b - t) r r = reading a b r r := by
  funext n
  unfold reading
  ring

/-- Three readings do not suffice even with strictly decaying, distinct components.
The traces agree through step two but separate at step three. -/
theorem three_insufficient :
    ∃ a b r s c d u v : K,
      0 < a ∧ 0 < b ∧ 0 < r ∧ r < s ∧ s < 1 ∧
      0 < c ∧ 0 < d ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      (∀ n < 3, reading a b r s n = reading c d u v n) ∧
      reading a b r s 3 ≠ reading c d u v 3 := by
  refine ⟨1 / 2, 1 / 2, 1 / 4, 3 / 4, 4 / 13, 9 / 13, 1 / 8, 2 / 3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try solve | norm_num [reading]
  intro n hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num [reading]

end Examples.TwoComponentDecay
