/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.NuclearAndRadiochemistry.IsochronAgeError

/-! Worked checks for worst-case isochron ages. The isotope ratios and error sizes are illustrative.
The slope is `exp (rate * age) - 1`. -/

namespace FormalChemTest.IsochronAgeError

open FormalChem.Foundations.IntervalReadingRecovery
open FormalChem.Foundations.UncertainPointSlopeRecovery
open FormalChem.NuclearAndRadiochemistry.IsochronAgeError

variable {rate : ℝ}

/-- Parent ratios between `0.1` and `1` with relative error one percent, daughter ratios with error
`0.0001`, no age limit: the least age error is `log (911 / 889) / (2 * rate)`. -/
example (hr : 0 < rate) :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc (1 / 10) 1) ∧
        B ∈ ageError rate (Set.Ici 0) (lowEnd 0 (1 / 100) x) (highEnd 0 (1 / 100) x)
          fun _ => 1 / 10000} (Real.log (911 / 889) / (2 * rate)) := by
  convert isLeast_ageDesignError_ends (p := 1 / 10) (q := 1) (a := 0) (r := 1 / 100)
    (ε := 1 / 10000) hr (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) using 3
  norm_num [endPoint]

/-- The same ratios with slopes at most `0.066`: the factor in `1 + slope` drops from
`911 / 889` to `485563 / 484637`, about a thirteenth of the excess over one. -/
example :
    IsLeast {B | ∃ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ Set.Icc (1 / 10) 1) ∧
        B ∈ logError (lowEnd 0 (1 / 100) x) (highEnd 0 (1 / 100) x) (fun _ => 1 / 10000)
          (Set.Ioi 0) (Set.Icc 0 (66 / 1000))} (Real.log (485563 / 484637) / 2) := by
  convert isLeast_logDesignError_ends_capped (M := 66 / 1000) (p := 1 / 10) (q := 1) (a := 0)
    (r := 1 / 100) (ε := 1 / 10000) isFree_Ioi (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [endPoint]) using 3
  norm_num [endPoint, cappedValue]

/-- Parent errors of ten percent between `1` and `1.2`: the ranges overlap, so without an age limit
no suite gives any guarantee. -/
example (hr : 0 < rate) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc 1 (12 / 10)) :
    ageError rate (Set.Ici 0) (lowEnd 0 (1 / 10) x) (highEnd 0 (1 / 10) x) (fun _ => 0) = ∅ := by
  have hd := isDesign_affine (a := 0) (r := 1 / 10) (ε := 0) zero_le_one le_rfl (by norm_num)
    le_rfl hx
  rw [← Set.not_nonempty_iff_eq_empty, ageError_nonempty_iff hr hd]
  rintro ⟨i, j, hij⟩
  have := gap_le_ends zero_le_one le_rfl (by norm_num) hx hij
  norm_num at this
  linarith

/-- Exact parent ratios `1` and `2`, daughter error `1 / 8`: a finite age error without an age
limit. -/
example (hr : 0 < rate) :
    IsLeast (ageError rate (Set.Ici 0) ![1, 2] ![1, 2] ![1 / 8, 1 / 8])
      (Real.log (3 / 2) / (2 * rate)) := by
  convert isLeast_ageError_two hr (l := ![1, 2]) (u := ![1, 2]) (e := ![1 / 8, 1 / 8])
    ⟨fun _ => le_rfl, by intro i; fin_cases i <;> norm_num⟩ (by norm_num) using 3
  norm_num

/-- With parent error, however small, and no cap, the slope itself has no guarantee although the
age has one. -/
example : slopeError ![1, 2] ![1, 3] ![0, 0] (Set.Ioi 0) (Set.Ici 0) = ∅ := by
  have hd : IsDesign (![1, 2] : Fin 2 → ℝ) ![1, 3] ![0, 0] :=
    ⟨by intro i; fin_cases i <;> norm_num, by intro i; fin_cases i <;> norm_num⟩
  rw [← Set.not_nonempty_iff_eq_empty, slopeError_nonempty_iff hd isFree_Ioi]
  rintro ⟨i, j, hi, hj, hij⟩
  fin_cases i <;> fin_cases j <;> first | (norm_num at hij; done) | norm_num at hi

end FormalChemTest.IsochronAgeError
