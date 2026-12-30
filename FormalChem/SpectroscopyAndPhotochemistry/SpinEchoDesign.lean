module

public import FormalChem.SpectroscopyAndPhotochemistry.SpinEcho
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Minimax CPMG design under uniform log error

## ModelAssumptions

At fixed T let y be negative log amplitude and x the unit-diffusivity
exponent. A single unknown intercept is shared across counts. Log errors
can vary adversarially within a common bound. The design comparison does
not charge for pulses or model count-dependent errors.

The forward law is SpinEcho.cpmgExponent_closed (ideal equal-spacing CPMG).
-/

@[expose] public section
noncomputable section

namespace FormalChem.SpectroscopyAndPhotochemistry.SpinEchoDesign

open FormalChem.SpectroscopyAndPhotochemistry.SpinEcho

/-- Sharp uniform error radius for a positive range of weights. -/
def radius (ε L H : ℝ) : ℝ := 2 * ε / (H - L)

/-- Secant estimate at the extreme weights. -/
def estimate (L H u v : ℝ) : ℝ := (v - u) / (H - L)

/-- Uniform guarantee with an arbitrary intercept b. -/
theorem error_bound {ε L H u v b D : ℝ} (h : L < H)
    (hu : |u - (b + D * L)| ≤ ε) (hv : |v - (b + D * H)| ≤ ε) :
    |estimate L H u v - D| ≤ radius ε L H := by
  have hp := sub_pos.mpr h
  unfold estimate radius
  have hid : (v - u) / (H - L) - D = (v - u - D * (H - L)) / (H - L) := by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [hid, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp]
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Opposite endpoint errors attain the bound for every true slope. -/
theorem attain {ε L H : ℝ} (he : 0 ≤ ε) (h : L < H) (b D : ℝ) :
    ∃ u v : ℝ, |u - (b + D * L)| ≤ ε ∧ |v - (b + D * H)| ≤ ε ∧
      estimate L H u v - D = radius ε L H := by
  refine ⟨b + D * L - ε, b + D * H + ε, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  unfold estimate radius
  have hn := (sub_pos.mpr h).ne'
  field_simp
  <;> ring

/-- No estimator on the entire dataset can guarantee a smaller radius.
The same readings fit slopes zero and twice the radius with different
intercepts, including at every intermediate weight. -/
theorem minimax_lower {ι : Type*} {ε L H : ℝ} (he : 0 ≤ ε) (h : L < H)
    (x : ι → ℝ) (hx : ∀ i, L ≤ x i ∧ x i ≤ H) (est : (ι → ℝ) → ℝ) :
    ∃ (y : ι → ℝ) (b D : ℝ), 0 ≤ D ∧
      (∀ i, |y i - (b + D * x i)| ≤ ε) ∧ radius ε L H ≤ |est y - D| := by
  let r := radius ε L H
  have hr : 0 ≤ r := div_nonneg (by linarith : 0 ≤ 2 * ε) (sub_pos.mpr h).le
  have hrw : r * (H - L) = 2 * ε := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  let y := fun i => r * (x i - L) - ε
  have hy : ∀ i, -ε ≤ y i ∧ y i ≤ ε := by
    intro i
    dsimp [y]
    have ha := mul_nonneg hr (sub_nonneg.mpr (hx i).1)
    have hb := mul_le_mul_of_nonneg_left (sub_le_sub_right (hx i).2 L) hr
    constructor <;> linarith
  by_cases hh : r ≤ est y
  · refine ⟨y, 0, 0, le_rfl, fun i => ?_, ?_⟩
    · simpa only [zero_mul, add_zero, sub_zero] using abs_le.mpr (hy i)
    · rw [sub_zero]
      exact hh.trans (le_abs_self _)
  · refine ⟨y, -2 * (r * L + ε), 2 * r, by linarith, fun i => ?_, ?_⟩
    · have hi := hy i
      dsimp [y] at hi ⊢
      exact abs_le.mpr ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · change r ≤ |est y - 2 * r|
      exact le_trans (by linarith : r ≤ -(est y - 2 * r)) (neg_le_abs _)

/-- The smallest and largest permitted positive counts give the smallest
guaranteed radius among all admissible pairs. -/
theorem extreme_counts {γ G T ε : ℝ} (hg : 0 < γ) (hG : 0 < G) (ht : 0 < T)
    (he : 0 ≤ ε) {a i j z : ℕ} (ha : 0 < a) (hai : a ≤ i) (hij : i < j)
    (hjz : j ≤ z) :
    radius ε (cpmgExponent 1 γ G T z) (cpmgExponent 1 γ G T a) ≤
      radius ε (cpmgExponent 1 γ G T j) (cpmgExponent 1 γ G T i) := by
  have anti : ∀ m n : ℕ, 0 < m → m ≤ n →
      cpmgExponent 1 γ G T n ≤ cpmgExponent 1 γ G T m := by
    intro m n hm hmn
    rcases hmn.eq_or_lt with h | h
    · rw [h]
    · exact (cpmgExponent_strictAnti 1 γ G T one_pos hg hG ht hm h).le
  have hi := ha.trans_le hai
  have hgap := cpmgExponent_strictAnti 1 γ G T one_pos hg hG ht hi hij
  exact div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * ε) (sub_pos.mpr hgap)
    (sub_le_sub (anti a i ha hai) (anti j z (hi.trans hij) hjz))

end FormalChem.SpectroscopyAndPhotochemistry.SpinEchoDesign
