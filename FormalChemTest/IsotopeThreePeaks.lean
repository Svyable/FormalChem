/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import FormalChem.AnalyticalChemistry.IsotopeThreePeaks
import Mathlib.Tactic

/-! # Exact isotope peak ratio inversion controls -/

@[expose] public section

namespace FormalChemTest.IsotopeThreePeaks

open FormalChem.AnalyticalChemistry.IsotopeThreePeaks
open FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry

/-- The first three heights identify four atoms and a one-third fraction. -/
theorem four_atom_fit : FitsThree 16 32 24 4 (1 / 3) 81 := by
  norm_num [FitsThree, peak, binary_peak_formula, Nat.choose]

/-- Independent report with the same first two heights is a two-atom fit. -/
theorem two_atom_fit : FitsThree 16 32 16 2 (1 / 2) 64 := by
  norm_num [FitsThree, peak, binary_peak_formula, Nat.choose]

/-- Zero second satellite is the valid one-atom limit, not a divide-by-zero. -/
theorem one_atom_fit : FitsThree 1 1 0 1 (1 / 2) 2 := by
  norm_num [FitsThree, peak, binary_peak_formula, Nat.choose]

/-- The complete inverse uniquely identifies the four-atom witness. -/
theorem four_atom_unique {n : ℕ} {p g : ℝ} (h : FitsThree 16 32 24 n p g) :
    n = 4 ∧ p = 1 / 3 ∧ g = 81 :=
  fitsThree_unique h four_atom_fit

/-- A small change makes the inferred count strictly between integers. -/
theorem inconsistent_third_peak : ¬ ∃ n p g, FitsThree 16 32 25 n p g := by
  rintro ⟨n, p, g, h⟩
  have hn : (n : ℝ) = 32 / 7 := by
    calc
      _ = _ := (recover_parameters h).2.1
      _ = _ := by norm_num [inferredOdds]
  have hl : 4 < (n : ℝ) := by rw [hn]; norm_num
  have hu : (n : ℝ) < 5 := by rw [hn]; norm_num
  have hl' : 4 < n := by exact_mod_cast hl
  have hu' : n < 5 := by exact_mod_cast hu
  omega

end FormalChemTest.IsotopeThreePeaks
