/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry
import Mathlib.Tactic

/-!
# Three-peak identification of a binary isotope envelope

The first two adjacent peak ratios determine the odds and atom count, even when
a common positive intensity gain is unknown. This uses the native binomial
isotope polynomial and its coefficient theorem; no new envelope carrier.

SPEC-061 (SpectraLib): exact identified set, boundary at one atom, and
non-identifiability when the second satellite is unavailable.

Native source: `IsotopePatternMassSpectrometry.binary_peak_formula` and
`binary_peak_ratio` (FormalChem, Apache-2.0, revision fccae635). The inverse
uses the classical binomial ratio identities, not a claim of historical novelty.

## Physical Scope
- One common binary isotope group, known nominal heavy-substitution labels.
- Positive common gain, no additive baseline or mass-dependent response.
- No mixed-element formula inference, noise certificate or priority claim.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.IsotopeThreePeaks

open Polynomial IsotopePatternMassSpectrometry

noncomputable section

/-- Native binary-envelope peak with a common positive measurement gain. -/
def peak (n : ℕ) (p g : ℝ) (k : ℕ) : ℝ :=
  g * (binaryEnvelope n p).coeff k

/-- Two relative readings eliminate the common gain. -/
theorem peak_ratios {n : ℕ} (hn : 0 < n) {p g : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hg : 0 < g) :
    0 < peak n p g 0 ∧ 0 < peak n p g 1 ∧
    peak n p g 1 / peak n p g 0 = (n : ℝ) * (p / (1 - p)) ∧
    peak n p g 2 / peak n p g 1 = ((n : ℝ) - 1) * (p / (1 - p)) / 2 := by
  have hb : 0 < 1 - p := sub_pos.mpr hp1
  have hc0 : 0 < (binaryEnvelope n p).coeff 0 := by
    simpa [binary_peak_formula] using (pow_pos hb n)
  have hchoose : 0 < n.choose 1 := Nat.choose_pos hn
  have hc1 : 0 < (binaryEnvelope n p).coeff 1 := by
    rw [binary_peak_formula]
    positivity
  have ha : peak n p g 1 / peak n p g 0 = (n : ℝ) * (p / (1 - p)) := by
    unfold peak
    rw [mul_div_mul_left _ _ hg.ne', (binary_peak_ratio n hp hp1).1]
    ring
  have hrecur : (binaryEnvelope n p).coeff 2 * (2 * (1 - p)) =
      (binaryEnvelope n p).coeff 1 * (((n : ℝ) - 1) * p) := by
    by_cases h : n = 1
    · subst n
      norm_num [binary_peak_formula]
    · have hn1 : 1 ≤ n := hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa only [Nat.cast_one] using
          (Nat.cast_sub hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - ((1 : ℕ) : ℝ))
      have hchoose2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [← hcast]
        have hnat : n.choose 2 * 2 = n * (n - 1) := by
          simpa using Nat.choose_succ_right_eq n 1
        exact_mod_cast hnat
      have he : n - 1 = n - 2 + 1 := by omega
      rw [binary_peak_formula, binary_peak_formula, he, pow_succ (1 - p)]
      simp only [pow_one, Nat.choose_one_right]
      linear_combination (p ^ 2 * (1 - p) ^ (n - 2) * (1 - p)) * hchoose2
  have ha2 : peak n p g 2 / peak n p g 1 =
      ((n : ℝ) - 1) * (p / (1 - p)) / 2 := by
    unfold peak
    rw [mul_div_mul_left _ _ hg.ne']
    apply (div_eq_iff hc1.ne').2
    field_simp [hb.ne']
    nlinarith only [hrecur]
  exact ⟨mul_pos hg hc0, mul_pos hg hc1, ha, ha2⟩

/-- The first two ratios subtract to the actual heavy-to-light odds. -/
def inferredOdds (y0 y1 y2 : ℝ) : ℝ := y1 / y0 - 2 * (y2 / y1)

/-- Physical parameters for three exact measured native peaks. -/
def FitsThree (y0 y1 y2 : ℝ) (n : ℕ) (p g : ℝ) : Prop :=
  0 < n ∧ 0 < p ∧ p < 1 ∧ 0 < g ∧
    y0 = peak n p g 0 ∧ y1 = peak n p g 1 ∧ y2 = peak n p g 2

/-- A positive odds value gives an admissible isotope fraction. -/
theorem odds_inverse {q : ℝ} (hq : 0 < q) :
    0 < q / (1 + q) ∧ q / (1 + q) < 1 ∧
      (q / (1 + q)) / (1 - q / (1 + q)) = q := by
  have hd : 0 < 1 + q := by positivity
  have hp1 : q / (1 + q) < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨div_pos hq hd, hp1, ?_⟩
  apply (div_eq_iff (sub_pos.mpr hp1).ne').2
  field_simp [hd.ne']; ring

/-- The fitted parameters are uniquely determined by the three observations. -/
theorem recover_parameters {y0 y1 y2 : ℝ} {n : ℕ} {p g : ℝ}
    (h : FitsThree y0 y1 y2 n p g) :
    0 < inferredOdds y0 y1 y2 ∧
      (n : ℝ) = (y1 / y0) / inferredOdds y0 y1 y2 ∧
      p = inferredOdds y0 y1 y2 / (1 + inferredOdds y0 y1 y2) ∧
      g = y0 / (1 - p) ^ n := by
  obtain ⟨hn, hp, hp1, hg, h0, h1, h2⟩ := h
  have hb : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨_, _, hr0, hr1⟩ := peak_ratios hn hp hp1 hg
  have hq : inferredOdds y0 y1 y2 = p / (1 - p) := by
    rw [inferredOdds, h0, h1, h2, hr0, hr1]
    ring
  have hqpos : 0 < inferredOdds y0 y1 y2 := by rw [hq]; positivity
  refine ⟨hqpos, ?_, ?_, ?_⟩
  · rw [hq, h0, h1, hr0, mul_div_cancel_right₀ _ (div_pos hp hb).ne']
  · rw [hq]
    have hden : 0 < 1 + p / (1 - p) := by positivity
    apply (eq_div_iff hden.ne').2
    field_simp [hb.ne']; ring
  · rw [h0, peak, binary_peak_formula]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    exact (mul_div_cancel_right₀ g (pow_pos hb n).ne').symm

private theorem fit_first_two {y0 y1 q : ℝ} (h0 : 0 < y0) (hq : 0 < q)
    {n : ℕ} (hn : 0 < n) (hr : y1 / y0 = (n : ℝ) * q) :
    let p := q / (1 + q)
    let g := y0 / (1 - p) ^ n
    0 < p ∧ p < 1 ∧ 0 < g ∧
      y0 = peak n p g 0 ∧ y1 = peak n p g 1 := by
  dsimp only
  let p := q / (1 + q)
  let g := y0 / (1 - p) ^ n
  have hp : 0 < p := (odds_inverse hq).1
  have hp1 : p < 1 := (odds_inverse hq).2.1
  have hq' : p / (1 - p) = q := (odds_inverse hq).2.2
  change 0 < p ∧ p < 1 ∧ 0 < g ∧ y0 = peak n p g 0 ∧ y1 = peak n p g 1
  have hb : 0 < 1 - p := sub_pos.mpr hp1
  have hg : 0 < g := div_pos h0 (pow_pos hb n)
  have hy0 : y0 = peak n p g 0 := by
    rw [peak, binary_peak_formula]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    exact (div_mul_cancel₀ y0 (pow_pos hb n).ne').symm
  obtain ⟨_, _, ha, _⟩ := peak_ratios hn hp hp1 hg
  rw [← hy0, hq', ← hr] at ha
  have he := (div_eq_iff h0.ne').mp ha
  have hy1 : y1 = peak n p g 1 := by
    calc
      y1 = (y1 / y0) * y0 := (div_mul_cancel₀ y1 h0.ne').symm
      _ = _ := he.symm
  exact ⟨hp, hp1, hg, hy0, hy1⟩

/-- Complete compatibility, including one atom whose second satellite is zero. -/
theorem exists_fitsThree_iff {y0 y1 y2 : ℝ}
    (h0 : 0 < y0) (h1 : 0 < y1) :
    (∃ n p g, FitsThree y0 y1 y2 n p g) ↔
      0 < inferredOdds y0 y1 y2 ∧
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) = (y1 / y0) / inferredOdds y0 y1 y2 := by
  constructor
  · rintro ⟨n, p, g, h⟩
    exact ⟨(recover_parameters h).1, n, h.1, (recover_parameters h).2.1⟩
  · rintro ⟨hq, n, hn, hN⟩
    let q := inferredOdds y0 y1 y2
    let p := q / (1 + q)
    let g := y0 / (1 - p) ^ n
    have hr : y1 / y0 = (n : ℝ) * q :=
      ((div_eq_iff hq.ne').mp hN.symm)
    have hf := fit_first_two h0 hq hn hr
    change 0 < p ∧ p < 1 ∧ 0 < g ∧ y0 = peak n p g 0 ∧ y1 = peak n p g 1 at hf
    obtain ⟨hp, hp1, hg, hy0, hy1⟩ := hf
    have hpq : p / (1 - p) = q := (odds_inverse hq).2.2
    obtain ⟨_, _, _, ha⟩ := peak_ratios hn hp hp1 hg
    have htarget : y2 / y1 = ((n : ℝ) - 1) * q / 2 := by
      have hqeq : q = y1 / y0 - 2 * (y2 / y1) := rfl
      linarith only [hr, hqeq]
    rw [← hy1, hpq, ← htarget] at ha
    have he := (div_eq_iff h1.ne').mp ha
    have hy2 : y2 = peak n p g 2 := by
      calc
        y2 = (y2 / y1) * y1 := (div_mul_cancel₀ y2 h1.ne').symm
        _ = _ := he.symm
    exact ⟨n, p, g, hn, hp, hp1, hg, hy0, hy1, hy2⟩

/-- Two admissible fits to the three measurements have the same physical parameters. -/
theorem fitsThree_unique {y0 y1 y2 : ℝ} {n m : ℕ} {p q g h : ℝ}
    (hF : FitsThree y0 y1 y2 n p g) (hG : FitsThree y0 y1 y2 m q h) :
    n = m ∧ p = q ∧ g = h := by
  obtain ⟨_, hn, hp, hg⟩ := recover_parameters hF
  obtain ⟨_, hm, hq, hh⟩ := recover_parameters hG
  have he : n = m := by exact_mod_cast hn.trans hm.symm
  have hf : p = q := hp.trans hq.symm
  rw [← he, ← hf] at hh
  exact ⟨he, hf, hg.trans hh.symm⟩

/-- Vanishing second satellite is precisely the one-atom boundary. -/
theorem fitsThree_one_iff {y0 y1 y2 : ℝ} {n : ℕ} {p g : ℝ}
    (h : FitsThree y0 y1 y2 n p g) : n = 1 ↔ y2 = 0 := by
  obtain ⟨hn, hp, hp1, hg, _, h1, h2⟩ := h
  obtain ⟨_, hpos, _, hr⟩ := peak_ratios hn hp hp1 hg
  have hpos' : 0 < y1 := by simpa only [h1] using hpos
  have hq : 0 < p / (1 - p) := div_pos hp (sub_pos.mpr hp1)
  have he : y2 / y1 = ((n : ℝ) - 1) * (p / (1 - p)) / 2 := by
    rw [h2, h1]
    exact hr
  constructor
  · intro hn1
    have hz : y2 / y1 = 0 := by
      simpa only [hn1, Nat.cast_one, sub_self, zero_mul, zero_div] using he
    exact (div_eq_zero_iff.mp hz).resolve_right hpos'.ne'
  · intro hz
    rw [hz, zero_div] at he
    have hp' : ((n : ℝ) - 1) * (p / (1 - p)) = 0 := by linarith only [he]
    have hn' := (mul_eq_zero.mp hp').resolve_right hq.ne'
    exact_mod_cast (show (n : ℝ) = 1 by linarith only [hn'])

/-- Two positive heights alone cannot distinguish any positive atom count. -/
theorem first_two_every_count {y0 y1 : ℝ} (h0 : 0 < y0) (h1 : 0 < y1)
    (n : ℕ) (hn : 0 < n) :
    ∃ p g : ℝ, 0 < p ∧ p < 1 ∧ 0 < g ∧
      y0 = peak n p g 0 ∧ y1 = peak n p g 1 := by
  let q := (y1 / y0) / (n : ℝ)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < q := div_pos (div_pos h1 h0) hnr
  have hr : y1 / y0 = (n : ℝ) * q := by
    dsimp only [q]
    field_simp [hnr.ne']
  exact ⟨q / (1 + q), y0 / (1 - q / (1 + q)) ^ n, fit_first_two h0 hq hn hr⟩

end
end FormalChem.AnalyticalChemistry.IsotopeThreePeaks
